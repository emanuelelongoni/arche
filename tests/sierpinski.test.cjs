const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, anchor = '', javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({ javaScriptEnabled, offline: true,
    viewport: { width: 320, height: 720 } })
  context.setDefaultTimeout(3000)
  context.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  const page = await context.newPage()
  await page.goto(pathToFileURL('library/study/sierpinski.html').href + anchor)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const follow = (page, name) => page.getByRole('link', {name}).press('Enter')
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('recover the patches from a complete file and check the empty survey', async t => {
  const page = await open(t)
  assert.match(await read(page), /∅.*\{1\}.*continuous.*empty/is)
  const note = page.getByRole('textbox', {name: /recovery/i})
  await note.fill('Keep the points where the row reads one.')
  assert.equal(await page.evaluate(() => window.find('characteristic')), false)
  await reveal(page, /^File hint 1/)
  assert.doesNotMatch(await read(page), /χ/)
  await reveal(page, /^File hint 2/)
  assert.doesNotMatch(await read(page), /characteristic/)
  await reveal(page, /^Restore the file/)
  assert.match(await read(page), /χ.*point.*∅, U and X.*topology.*empty function/is)
  await follow(page, /resume my recovery/i)
  assert.equal(await note.inputValue(), 'Keep the points where the row reads one.')
  await fits(page)
})

for (const scripts of [true, false]) {
  test('both starts teach open patches before the survey, scripts ' + scripts, async t => {
    const page = await open(t, '', scripts)
    for (const guided of [true, false]) {
      const name = guided ? /start with subsets/i : /know inverse images/i
      await page.getByRole('radio', { name }).check()
      const visible = await read(page)
      assert.match(visible, /topology.*subsets.*open sets.*patches.*∅ and X.*union.*finite intersection.*Top\(X, S\)/is)
      assert.match(visible, /f⁻¹\(V\).*continuous.*open inverse image/is)
      assert.equal(/mark every column/i.test(visible), guided)
      assert.doesNotMatch(visible, /characteristic function|fibre over 1/i)
      await fits(page)
    }
  })

  test('change keys without losing the sites or my repair, scripts ' + scripts, async t => {
    const page = await open(t, '#switch', scripts)
    await page.getByRole('radio', { name: /know inverse images/i }).check()
    const task = page.getByRole('region', {name: /key changes/i})
    assert.match(await task.innerText(), /\{0\}.*\{1\}.*repair/is)
    const note = page.getByRole('textbox', {name: /repair/i})
    await note.fill('Keep the sites, switch the outputs.')
    const [separation] = await Promise.all([
      page.waitForEvent('popup'), follow(page, /two alarms/i)
    ])
    await separation.waitForLoadState()
    assert.match(separation.url(), /separation.html#alarms$/)
    assert.match(await read(separation), /T₀.*T₁/s)
    await separation.close()
    await reveal(page, /^Key hint 1/)
    assert.doesNotMatch(await task.innerText(), /closed/)
    await reveal(page, /^Key hint 2/)
    await reveal(page, /^Repair the key/)
    assert.match(await task.innerText(), /closed.*0.*1.*continuous.*\{0\}.*open/is)
    await follow(page, /resume my repair/i)
    assert.equal(await note.inputValue(), 'Keep the sites, switch the outputs.')
    await fits(page)
  })
}

test('test a change of sites from scratch and return to the file', async t => {
  const page = await open(t, '#move')
  const task = page.getByRole('region', {name: /change of sites/i})
  assert.match(await task.innerText(), /X → Y.*Y → S.*every.*continuous/is)
  const note = page.getByRole('textbox', {name: /test of h/i})
  await note.fill('Do I have enough rows to test every open?')
  await reveal(page, /^Move hint 1/)
  assert.doesNotMatch(await task.innerText(), /χ/)
  await reveal(page, /^Move hint 2/)
  await reveal(page, /^Audit the move/)
  assert.match(await task.innerText(), /inverse image.*open.*χ.*continuous/is)
  assert.equal(await page.evaluate(() => window.find('each column is')), false)
  await fits(page)
  await follow(page, /resume the test/i)
  assert.match(await note.inputValue(), /enough rows/)
  await follow(page, /back to my file/i)
  assert.match(page.url(), /#recovery$/)
})

test('read a column using the pointwise test, with no grade or automatic disclosure', async t => {
  const page = await open(t)
  await follow(page, /hold a site fixed/i)
  const task = page.getByRole('region', {name: /column/i})
  const note = page.getByRole('textbox', {name: /column/i})
  await note.fill('Keep x fixed, vary z.')
  const [family] = await Promise.all([
    page.waitForEvent('popup'), follow(page, /pointwise test/i)
  ])
  await family.waitForLoadState()
  assert.match(family.url(), /family.html#diagonal$/)
  assert.match(await read(family), /pointwise/i)
  await family.close()
  await reveal(page, /^Column hint 1/)
  await reveal(page, /^Column hint 2/)
  await reveal(page, /^Compare columns/)
  assert.match(await task.innerText(), /fixed.*continuous.*open in Z/is)
  await follow(page, /resume my column/i)
  assert.match(await note.inputValue(), /vary z/)
  assert.equal(await page.evaluate(() => window.find('empty function')), false)
  await fits(page)
})

test('inspect the evidence for my repair before revealing any comparison', async t => {
  const page = await open(t, '#switch')
  const note = page.getByRole('textbox', {name: /repair/i})
  await note.fill('Only the zeroes have to be open.')
  assert.equal(await page.evaluate(() => window.find('wrongKey')), false)
  await reveal(page, /^Sources and evidence/)
  const [chapter] = await Promise.all([
    page.waitForEvent('popup'), follow(page, /^Chapter 1$/)
  ])
  await chapter.waitForLoadState()
  assert.match(await chapter.locator('body').innerText(), /Example 1\.9/)
  await chapter.close()
  const { readFile } = await import('node:fs/promises')
  for (const [label, expected] of [
    ['Chapter 0', /B\.p005-008\.inverse-images/],
    ['Chapter 1', /Example 1\.9/],
    ['Recover every patch', /proves: top\.sierpinski\.classify/],
    ['Restore the topology', /proves: top\.sierpinski\.restore/],
    ['No sites', /proves: top\.sierpinski\.empty/],
    ['Failed row', /refutes: top\.sierpinski\.switch/],
    ['New dictionary', /proves: top\.sierpinski\.repair/],
    ['Change of sites', /proves: top\.sierpinski\.audit/],
    ['Fixed column', /proves: top\.sierpinski\.columns/],
    ['Lean source', /theorem wrongKey/],
    ['Import checks', /import Arche/],
    ['Proof guide', /B\.x0\.6/]
  ]) {
    const link = page.getByRole('link', {name: label, exact: true})
    const href = await link.getAttribute('href')
    assert.match(await readFile(new URL(href, page.url()), 'utf8'), expected)
  }
  await fits(page)
  await follow(page, /back to my row/i)
  assert.match(await note.inputValue(), /zeroes/)
  assert.equal(await page.evaluate(() => window.find('Diagnose the old rule')), false)
})

test('enter at a single column without loading scripts or trying an earlier task', async t => {
  const page = await open(t, '#column', false)
  const task = page.getByRole('region', {name: /column/i})
  assert.match(await task.innerText(), /S = \{0, 1\}.*∅, \{1\}, S/s)
  await reveal(page, /^Compare columns/)
  assert.match(await task.innerText(), /inverse image.*∅.*Z.*open in Z/is)
  await follow(page, /back to my column/i)
  assert.match(page.url(), /#column-note$/)
  await fits(page)
})
