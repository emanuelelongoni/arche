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

for (const scripts of [true, false]) {
  test(`start with the repeated term, scripts ${scripts ? 'on' : 'off'}`, async t => {
    const page = await open(t, '#repeat', scripts)
    const task = page.getByRole('region', {name: /extra line/i})
    const prompt = await task.innerText()
    assert.match(prompt, /G = C₂ × C₃.*R.*\(0,c\).*G > R > 0.*R ≥ R.*composition.*solvab/is)
    assert.doesNotMatch(prompt, /one coset|G\/R ≅/i)
    await task.getByRole('link', {name: /board/i}).press('Enter')
    assert.equal(new URL(page.url()).hash, '#board')
    assert.doesNotMatch(await read(page), /G\/R ≅/)
    await follow(page, /I know composition series/i)
    await reveal(page, /^Repeat hint 1/)
    await reveal(page, /^Repeat hint 2/)
    assert.doesNotMatch(await task.innerText(), /one coset/i)
    await reveal(page, /^Check the extra/)
    assert.match(await task.innerText(), /G\/R.*R\/R.*R\/0.*one coset.*prime.*simple.*abelian.*solvable/is)
    await follow(page, /resume my list/i)
    assert.equal(await page.getByRole('textbox', { name: /extra factor/i })
      .evaluate(el => el === document.activeElement), true)
    await fits(page)
  })
}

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

for (const scripts of [true, false]) {
  test(`try the scalar test without seeing which factors match, scripts ${scripts ? 'on' : 'off'}`, async t => {
    const page = await open(t, '#modules', scripts)
    const scalar = page.getByRole('region', {name: /scalar matter/i})
    const prompt = await scalar.innerText()
    assert.match(prompt, /abelian group.*integer.*additive.*bijection/is)
    assert.doesNotMatch(prompt, /four factors|their matches/i)
    await reveal(page, /^Compare the tests/)
    assert.match(await scalar.innerText(), /simple.*ℤ-linear/is)
    assert.doesNotMatch(await read(page), /crossed matches|first factor on each side|G\/R ≅/i)
    await follow(page, /apply the scalar test/i)
    const use = page.getByRole('region', {name: /four quotients/i})
    assert.match(await use.innerText(), /G = C₂ × C₃.*R.*\(0,c\).*C.*\(r,0\).*G > R > 0.*G > C > 0/is)
    await follow(page, /return to the board/i)
    assert.equal(new URL(page.url()).hash, '#board')
    assert.doesNotMatch(await read(page), /G\/R ≅/)
    await reveal(page, /^Match the factors/)
    await follow(page, /take my matches/i)
    await reveal(page, /^Application hint 1/)
    await reveal(page, /^Application hint 2/)
    assert.doesNotMatch(await use.innerText(), /crossed matches/i)
    await reveal(page, /^Check the application/)
    assert.match(await use.innerText(), /simple ℤ-modules.*G\/R.*C\/0.*R\/0.*G\/C.*ℤ-linear/is)
    await fits(page)
  })
}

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
  for (const [label, ...expected] of [
    [/original series example/i, /id: grp.series.eg-equivalent-series/],
    [/solvability test/i, /id: grp.solvable.solvable-group/],
    [/projection proof/i, /proves: grp.factors.maps/],
    [/factor matches/i, /proves: grp.factors.cross/],
    [/repeated term/i, /solves: grp\.factors\.repeat/, /atom: grp\.factors\.cross/],
    [/chain witness/i, /refutes: grp.factors.arbitrary/],
    [/scalar question/i, /atom: grp\.homs\.isomorphic-groups/],
    [/module solution/i, /solves: grp\.factors\.modules/],
    [/board application/i, /solves: grp\.factors\.application/, /atom: grp\.factors\.cross/],
    [/proof guide/i, /G.series.012.*G.solvable.024/s],
    [/lean certificate/i, /theorem obstruction.*theorem transfer/s],
    [/import checks/i, /import Arche/]
  ]) {
    const href = await page.getByRole('link', {name: label}).getAttribute('href')
    const record = await readFile(new URL(href, page.url()), 'utf8')
    for (const pattern of expected) assert.match(record, pattern)
  }
  assert.doesNotMatch(await read(page), /G\/R ≅|hgH ≠ gH/)
  await fits(page)
})
