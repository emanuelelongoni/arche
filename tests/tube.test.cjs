const { test } = require('node:test')
const assert = require('node:assert/strict')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, entry = '', javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({ javaScriptEnabled, offline: true,
    viewport: { width: 320, height: 760 } })
  context.setDefaultTimeout(3000)
  context.on('request', req => assert.equal(new URL(req.url()).protocol, 'file:'))
  const page = await context.newPage()
  await page.goto(pathToFileURL('library/study/tube.html').href + entry)
  return page
}
const show = (region, name) => region.getByText(name).press('Enter')
const follow = (region, name) => region.getByRole('link', {name}).press('Enter')
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
const find = (page, term) => page.evaluate(t => window.find(t), term)

test('try the two heaters, then make one allowance for a whole compact slice', async t => {
  const p = await open(t)
  const rail = p.getByRole('region', {name: /rail/i})
  assert.match(await rail.innerText(), /2\/3.*1\/3.*0.*compact.*open/s)
  assert.equal(await find(p, 'all suitable pairs'), false)
  const note = rail.getByRole('textbox')
  await note.fill('Take the union on both axes.')
  await show(rail, /^Rail hint 1/)
  assert.doesNotMatch(await rail.innerText(), /3\/2/)
  await show(rail, /^Rail hint 2/)
  await show(rail, /^Check the rail/)
  assert.match(await rail.innerText(), /−1.*1.*3\/2.*all suitable pairs.*finite subcover.*same pair.*empty/is)
  await fits(p)
  await follow(rail, /retry/i)
  assert.equal(await note.inputValue(), 'Take the union on both axes.')
})

for (const [hash, heading, prompt, answer] of [
  ['rail', /rail/i, /setting.*compact.*covering.*X × Z.*∅|setting.*compact.*empty/is,
    /finite subcover.*same pair/is],
  ['miss', /miss/i, /compact.*closed.*complement.*finite.*empty/is,
    /complement.*finite subcover.*conversely.*missed.*same labels/is],
  ['shadow', /shadow/i, /compact.*projection.*closed.*example/is,
    /swap.*rectangle.*xy = 1.*nonzero.*between.*noncompact/is],
  ['tuple', /assemble/i, /filter.*product.*coordinate.*choice/is,
    /one index.*choice.*tuple.*finite.*Tychonoff/is]
]) {
  for (const scripts of [true, false]) {
    test('enter ' + hash + ' directly without the introduction, scripts ' + scripts, async t => {
      const page = await open(t, '#' + hash, scripts)
      await page.getByRole('radio', {name: /know open sets/i}).check()
      const section = page.getByRole('region', {name: heading})
      assert.match(await section.innerText(), prompt)
      const note = section.getByRole('textbox')
      await note.fill('Keep this question.')
      await show(section, /hint 1/i)
      assert.doesNotMatch(await section.innerText(), answer)
      await show(section, /hint 2/i)
      assert.doesNotMatch(await section.innerText(), answer)
      await show(section, /^Check (the|both)/)
      assert.match(await section.innerText(), answer)
      await fits(page)
      await follow(section, /retry/i)
      assert.equal(await note.inputValue(), 'Keep this question.')
    })
  }
}

for (const scripts of [true, false]) {
  test('take a detour and inspect the evidence with an unfinished answer, scripts ' + scripts, async t => {
    const page = await open(t)
    await follow(page, /try exercise 2\.17/i)
    assert.match(page.url(), /#shadow$/)
    const note = page.getByRole('textbox', {name: /shadow/i})
    await note.fill('Does the other factor matter?')
    if (scripts) assert.equal(await find(page, 'xy = 1'), false)
    const [detour] = await Promise.all([
      page.waitForEvent('popup'), follow(page, /compare a moving sensor/i)])
    await detour.waitForLoadState()
    assert.match(detour.url(), /family.html#transpose$/)
    assert.equal(await detour.evaluate(() => window.opener), null)
    await detour.close()
    await show(page, /^Sources and evidence/)
    const [evidence] = await Promise.all([
      page.waitForEvent('popup'), follow(page, /proof guide/i)])
    await evidence.waitForLoadState()
    assert.match(evidence.url(), /tube\.md$/)
    assert.match(await evidence.locator('body').innerText(), /M068\.q08/)
    assert.equal(await evidence.evaluate(() => window.opener), null)
    await evidence.close()
    const { readFile } = await import('node:fs/promises')
    for (const [name, content] of [
      ['Finite proof', /proves: top\.family\.tube/], ['Both directions', /Arche\.Tube\.intersectionCriterion/],
      ['Projection solution', /solves: x\.top\.tube\.shadow/], ['Filter step', /Arche\.Tube\.assemble/],
      ['Book exercise', /B\.x2\.17/], ['Lean source', /theorem noTube/],
      ['Import test', /import Arche/]
    ]) {
      const link = page.getByRole('link', {name, exact: true})
      assert.equal(await link.getAttribute('target'), '_blank')
      assert.equal(await link.getAttribute('rel'), 'noopener')
      const url = new URL(await link.getAttribute('href'), page.url())
      assert.match(await readFile(url, 'utf8'), content)
    }
    await follow(page, /resume the shadow/i)
    assert.equal(await note.inputValue(), 'Does the other factor matter?')
    if (scripts) assert.equal(await find(page, 'xy = 1'), false)
    await fits(page)
  })
}
