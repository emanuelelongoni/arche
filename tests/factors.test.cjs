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
  await page.goto(pathToFileURL('library/study/factors.html').href + anchor)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const follow = (page, name) => page.getByRole('link', { name }).press('Enter')
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('predict both orders before matching the four factors and testing solvability', async t => {
  const page = await open(t)
  assert.match(await read(page), /G > R > 0.*G > C > 0/s)
  const note = page.getByRole('textbox', { name: /prediction/i })
  await note.fill('Does a whole row count as one?')
  assert.equal(await page.evaluate(() => window.find('G/R ≅')), false)
  await reveal(page, /^Board hint 1/)
  await reveal(page, /^Board hint 2/)
  assert.doesNotMatch(await read(page), /G\/R ≅/)
  await reveal(page, /^Match the factors/)
  assert.match(await read(page), /G\/R ≅ C₂.*R\/0 ≅ C₃.*G\/C ≅ C₃.*C\/0 ≅ C₂.*prime.*solvable.*Jordan–Hölder/is)
  await follow(page, /resume my prediction/i)
  assert.equal(await note.inputValue(), 'Does a whole row count as one?')
  await fits(page)
})

test('repeat the middle and distinguish abelian factors from simple ones offline', async t => {
  const page = await open(t, '#repeat', false)
  const task = page.getByRole('region', {name: /extra line/i})
  assert.match(await task.innerText(), /R ≥ R.*composition.*solvab/is)
  await reveal(page, /^Repeat hint 1/)
  await reveal(page, /^Repeat hint 2/)
  assert.doesNotMatch(await task.innerText(), /one coset/i)
  await reveal(page, /^Check the extra/)
  assert.match(await task.innerText(), /G\/R.*R\/R.*R\/0.*one coset.*abelian.*solvable.*simple/is)
  await follow(page, /resume my list/i)
  assert.equal(await page.getByRole('textbox', { name: /extra factor/i })
    .evaluate(el => el === document.activeElement), true)
  await fits(page)
})

test('test the arbitrary-chain proposal by multiplying the same coset two ways', async t => {
  const page = await open(t, '#chain')
  const task = page.getByRole('region', {name: /chain/i})
  assert.match(await task.innerText(), /S₃.*fix.*0.*h = \(1 2\).*g = \(0 1\)/is)
  await reveal(page, /^Chain hint 1/)
  await reveal(page, /^Chain hint 2/)
  assert.doesNotMatch(await task.innerText(), /hgH ≠ gH/i)
  await reveal(page, /^Check the products/)
  assert.match(await task.innerText(), /g⁻¹hg.*0.*2.*normal.*hgH ≠ gH/is)
  assert.doesNotMatch(await read(page), /G\/R ≅/)
  await fits(page)
})

test('arrive from modules, visit rational coordinates and return with the scalar choice intact', async t => {
  const page = await open(t, '#modules')
  const note = page.getByRole('textbox', {name: /scalar test/i})
  await note.fill('What happens to minus one?')
  const [mix] = await Promise.all([page.waitForEvent('popup'), follow(page, /rational sliders/i)])
  await mix.waitForLoadState()
  assert.match(await read(mix), /ℚ²/)
  await mix.close()
  await follow(page, /resume my scalar test/i)
  assert.equal(await note.inputValue(), 'What happens to minus one?')
  await reveal(page, /^Scalar hint 1/)
  await reveal(page, /^Scalar hint 2/)
  assert.doesNotMatch(await read(page), /same subobjects/i)
  await reveal(page, /^Compare the tests/)
  assert.match(await read(page), /subgroup.*integer.*submodule.*simple.*linear/is)
  await follow(page, /return to the board/i)
  assert.equal(new URL(page.url()).hash, '#board')
  assert.doesNotMatch(await read(page), /G\/R ≅/)
  await fits(page)
})

test('follow the two group returns and inspect exact evidence without opening solutions', async t => {
  const page = await open(t, '#chain')
  const { readFile } = await import('node:fs/promises')
  await reveal(page, /^Sources and evidence/)
  for (const [label, expected] of [
    [/original series example/i, /id: grp.series.eg-equivalent-series/],
    [/solvability test/i, /id: grp.solvable.solvable-group/],
    [/projection proof/i, /proves: grp.factors.maps/],
    [/factor matches/i, /proves: grp.factors.cross/],
    [/repeated term/i, /solves: grp.factors.repeat/],
    [/chain witness/i, /refutes: grp.factors.arbitrary/],
    [/module solution/i, /solves: grp.factors.modules/],
    [/proof guide/i, /G.series.012.*G.solvable.024/s],
    [/lean certificate/i, /theorem obstruction.*theorem transfer/s],
    [/import checks/i, /import Arche/]
  ]) {
    const href = await page.getByRole('link', {name: label}).getAttribute('href')
    assert.match(await readFile(new URL(href, page.url()), 'utf8'), expected)
  }
  assert.doesNotMatch(await read(page), /G\/R ≅|hgH ≠ gH/)
  await fits(page)
})
