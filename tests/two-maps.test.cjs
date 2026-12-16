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
  await page.goto(pathToFileURL('library/study/two-maps.html').href + anchor)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const follow = (page, name) => page.getByRole('link', { name }).press('Enter')
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('try the finest choice before finding the missing test and resume my prediction', async t => {
  const page = await open(t)
  assert.match(await read(page), /∅.*\{1\}.*finest.*continuous/is)
  const note = page.getByRole('textbox', { name: /prediction/i })
  await note.fill('Does blank count as a signal?')
  assert.equal(await page.evaluate(() => window.find('discrete')), false)
  await reveal(page, /^Card hint 1/)
  assert.doesNotMatch(await read(page), /discrete/i)
  await reveal(page, /^Card hint 2/)
  assert.doesNotMatch(await read(page), /\{0\}/)
  await reveal(page, /^Check the cards/)
  assert.match(await read(page), /discrete.*identity.*\{0\}.*\{1\}/is)
  await follow(page, /resume my prediction/i)
  assert.equal(await note.inputValue(), 'Does blank count as a signal?')
  assert.equal(await note.evaluate(el => el === document.activeElement), true)
  await fits(page)
})

for (const scripts of [true, false]) {
  test('start directly with arrows, test every source and reverse the question, scripts ' + scripts, async t => {
    const page = await open(t, '#maps', scripts)
    await page.getByRole('radio', { name: /know inverse images/i }).check()
    assert.doesNotMatch(await read(page), /that pile/i)
    const task = page.getByRole('region', {name: /two maps/i})
    assert.match(await task.innerText(), /X → A.*X → B.*Z → X.*subbasis/is)
    const note = page.getByRole('textbox', {name: /construction/i})
    await note.fill('Leave room for intersections.')
    await reveal(page, /^Map hint 1/)
    await reveal(page, /^Map hint 2/)
    assert.doesNotMatch(await task.innerText(), /coarsest/i)
    await reveal(page, /^Build the topology/)
    assert.match(await task.innerText(), /coarsest.*f ∘ h.*g ∘ h.*intersection.*union/is)
    await follow(page, /resume my construction/i)
    assert.equal(await note.inputValue(), 'Leave room for intersections.')
    await follow(page, /reverse the arrows/i)
    const reverse = page.getByRole('region', { name: /entrances/i })
    assert.match(await reverse.innerText(), /A → X.*B → X.*X → Z/is)
    await reveal(page, /^Entrance hint 1/)
    await reveal(page, /^Entrance hint 2/)
    await reveal(page, /^Check the entrances/)
    assert.match(await reverse.innerText(), /finest.*k ∘ i.*k ∘ j/is)
    await fits(page)
  })
}

test('rewire a reader, visit the squares and return to the original prediction', async t => {
  const page = await open(t)
  const note = page.getByRole('textbox', { name: /prediction/i })
  await note.fill('Does silence tell us anything?')
  await follow(page, /change a wire/i)
  const task = page.getByRole('region', {name: /wire/i})
  assert.match(await task.innerText(), /\{1\}.*S → C.*both/is)
  await reveal(page, /^Wire hint 1/)
  await reveal(page, /^Wire hint 2/)
  await reveal(page, /^Compare the two lists/)
  assert.match(await task.innerText(), /\{0\}.*discrete.*indiscrete/is)
  const [squares] = await Promise.all([page.waitForEvent('popup'), follow(page, /two squares/i)])
  await squares.waitForLoadState()
  assert.match(squares.url(), /topology.html$/)
  assert.match(await read(squares), /pullback/i)
  await squares.close()
  await follow(page, /return to the original prediction/i)
  assert.equal(await note.inputValue(), 'Does silence tell us anything?')
  assert.doesNotMatch(await read(page), /copy machine’s first report/i)
  await fits(page)
})

test('inspect printed locations and the proof without opening a solution', async t => {
  const page = await open(t, '#maps')
  await reveal(page, /^Sources and evidence/)
  const [chapter] = await Promise.all([page.waitForEvent('popup'), follow(page, /chapter 1 map/i)])
  await chapter.waitForLoadState()
  assert.match(await chapter.locator('body').innerText(), /Theorem 1\.3.*Theorem 1\.4/s)
  await chapter.close()
  const { readFile } = await import('node:fs/promises')
  for (const [label, expected] of [[/Lean certificate/i, /theorem mapIn/],
    [/failed proposal/i, /refutes: top\.choice\.finest/],
    [/repaired test/i, /proves: top\.choice\.copy/],
    [/generated opens/i, /proves: top\.choice\.least/],
    [/machine test/i, /proves: top\.choice\.map-in/],
    [/retained opens/i, /proves: top\.choice\.greatest/],
    [/exit test/i, /proves: top\.choice\.map-out/],
    [/wiring task/i, /solves: x\.top\.choice\.wire/],
    [/import checks/i, /import Arche/], [/proof guide/i, /B\.x1\.8/]]) {
    const href = await page.getByRole('link', {name: label}).getAttribute('href')
    assert.match(await readFile(new URL(href, page.url()), 'utf8'), expected)
  }
  assert.doesNotMatch(await read(page), /discrete/i)
  await fits(page)
})

test('the wiring challenge stands on its own when opened directly without scripts', async t => {
  const page = await open(t, '#wire', false)
  const task = page.getByRole('region', {name: /wire/i})
  const prompt = await task.innerText()
  assert.match(prompt, /blank.*stamp.*Z → C.*C → Z.*continuous/is)
  assert.doesNotMatch(prompt, /discrete/i)
  await reveal(page, /^Compare the two lists/)
  await follow(page, /resume my two lists/i)
  assert.equal(await page.getByRole('textbox', {name: /two lists/i})
    .evaluate(el => el === document.activeElement), true)
  await fits(page)
})
