const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, anchor = '', javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({ offline: true, javaScriptEnabled,
    viewport: { width: 320, height: 720 } })
  context.setDefaultTimeout(3000)
  context.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  const page = await context.newPage()
  await page.goto(pathToFileURL('library/study/sine-curve.html').href + anchor)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const follow = (page, name) => page.getByRole('link', { name }).press('Enter')
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('colour a space from scratch, even when it could be empty', async t => {
  const page = await open(t, '#colour')
  const task = page.getByRole('region', {name: /two colours/i})
  assert.match(await task.innerText(), /Exercise 2.1.*disjoint.*discrete.*empty/is)
  const note = page.getByRole('textbox', {name: /two directions/i})
  await note.fill('Does a colour have to occur?')
  assert.equal(await page.evaluate(() => window.find('fibres')), false)
  await reveal(page, /^Colour hint 1/)
  assert.doesNotMatch(await task.innerText(), /fibres/)
  await reveal(page, /^Colour hint 2/)
  await reveal(page, /^Compare both directions/)
  assert.match(await task.innerText(), /fibres.*singletons.*cover.*empty/is)
  await follow(page, /resume my two directions/i)
  assert.equal(await note.inputValue(), 'Does a colour have to occur?')
  assert.equal(await note.evaluate(el => el === document.activeElement), true)
  await fits(page)
})

test('arrive at the implication with the interval fact but no earlier reading', async t => {
  const page = await open(t, '#journey', false)
  const task = page.getByRole('region', {name: /journey/i})
  assert.match(await task.innerText(), /discrete.*\[0, 1\].*connected.*path connected/is)
  await reveal(page, /^Journey hint 1/)
  await reveal(page, /^Journey hint 2/)
  await reveal(page, /^Follow a path/)
  assert.match(await task.innerText(), /k ∘ γ.*endpoints.*image.*f\(x\)/is)
  await fits(page)
})

for (const scripts of [true, false]) {
  test('start on the wall, reveal closure without the obstruction, scripts ' + scripts, async t => {
    const page = await open(t, '#wall', scripts)
    const task = page.getByRole('region', {name: /pen/i})
    assert.match(await task.innerText(), /sin\(1\/x\).*0 < x ≤ 1.*connected.*compact.*path/is)
    assert.match(await task.getByRole('img').getAttribute('aria-label'), /wall.*oscillations/i)
    const note = page.getByRole('textbox', {name: /pen route/i})
    await note.fill('What if the pen doubles back?')
    await reveal(page, /^Wall hint 1/)
    assert.doesNotMatch(await task.innerText(), /arcsin|last zero/)
    await reveal(page, /^Wall hint 2/)
    await reveal(page, /^Find the closure/)
    assert.match(await task.innerText(), /arcsin.*period.*sequence.*connected.*compact/is)
    assert.doesNotMatch(await task.innerText(), /last zero/i)
    await reveal(page, /^Path hint 1/)
    await reveal(page, /^Path hint 2/)
    await reveal(page, /^Check the crossing/)
    assert.match(await task.innerText(), /last zero.*compact.*strictly positive.*intermediate value.*contradiction/is)
    assert.match(await task.innerText(), /larger space F.*journey in F.*strictly positive.*F has no negative/is)
    await follow(page, /resume my pen route/i)
    assert.equal(await note.inputValue(), 'What if the pen doubles back?')
    await fits(page)
  })
}

test('test the reverse direction, visit a different binary detector and resume', async t => {
  const page = await open(t, '#fold', false)
  const task = page.getByRole('region', {name: /fold/i})
  assert.match(await task.innerText(), /ℝ → ℝ.*\|x\|.*image.*inverse image.*\{1\}/is)
  const note = page.getByRole('textbox', {name: /fold test/i})
  await note.fill('Does a colour on the inputs descend?')
  await reveal(page, /^Fold hint 1/)
  await reveal(page, /^Fold hint 2/)
  await reveal(page, /^Unfold the answer/)
  assert.match(await task.innerText(), /\[0, ∞\).*−1.*open.*same output/is)
  const [survey] = await Promise.all([page.waitForEvent('popup'), follow(page, /one open singleton/i)])
  await survey.waitForLoadState()
  assert.match(survey.url(), /sierpinski.html#file$/)
  await survey.close()
  await follow(page, /resume my fold test/i)
  assert.equal(await note.inputValue(), 'Does a colour on the inputs descend?')
  await follow(page, /return to the wall/i)
  assert.match(page.url(), /#wall$/)
  await fits(page)
})

test('separate the printed example from the cut-off version and check the handoff', async t => {
  const page = await open(t, '#wall')
  await page.getByRole('radio', { name: /know inverse images/i }).check()
  assert.doesNotMatch(await read(page), /gathers all inputs whose output/i)
  await reveal(page, /^Restore the printed example/)
  assert.match(await read(page), /Example 2.2.*x > 0.*overlap.*greatest.*no path/is)
  await reveal(page, /^Sources and evidence/)
  const [chapter] = await Promise.all([page.waitForEvent('popup'), follow(page, /chapter map/i)])
  await chapter.waitForLoadState()
  assert.match(await chapter.locator('body').innerText(), /Example 2.2.*Figure 2.1/s)
  await chapter.close()
  const { readFile } = await import('node:fs/promises')
  for (const [label, expected] of [[/Lean certificate/i, /theorem obstruction/],
    [/closure proof/i, /proves: top\.trace\.close/],
    [/ordered obstruction/i, /proves: top\.trace\.obstruction/],
    [/compact witness/i, /refutes: top\.trace\.converse/],
    [/exercise record/i, /B\.x2\.1/], [/import checks/i, /import Arche/],
    [/proof guide/i, /B\.x2\.2/]]) {
    const href = await page.getByRole('link', {name: label}).getAttribute('href')
    assert.match(await readFile(new URL(href, page.url()), 'utf8'), expected)
  }
  await fits(page)
})
