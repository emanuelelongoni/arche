const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function visit(t, anchor = '', scripts = true, width = 320) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ viewport: { width, height: 720 }, offline: true,
    javaScriptEnabled: scripts })
  page.on('request', req => assert.equal(new URL(req.url()).protocol, 'file:'))
  page.setDefaultTimeout(3000)
  await page.goto(pathToFileURL('library/study/ring-splitting.html').href + anchor)
  return page
}

const read = page => page.getByRole('main').innerText()
const open = (page, label) => page.getByText(label).press('Enter')
const fits = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)
const focused = box => box.evaluate(el => document.activeElement === el)

test('both demands precede any hints or corrections', async t => {
  const page = await visit(t)
  const prompt = await read(page)
  assert.match(prompt, /two-sided ideals/)
  assert.match(prompt, /I ∩ J = \{0\}/)
  assert.match(prompt, /nonzero.*e.*f/)
  assert.match(prompt, /ef = fe = 0/)
  assert.match(prompt, /I = Re.*J = Rf/)
  assert.match(prompt, /e \+ f = 1/)
  assert.match(prompt, /R = Re ⊕ Rf/)
  assert.doesNotMatch(prompt, /central|left ideals|zero summand|\be = 0|PN =/)
  assert.equal(await page.evaluate(() => window.find('central')), false)
  const box = page.getByRole('textbox', { name: /2\.25/ })
  await box.fill('I can split a sum. What does multiplication need?')
  await open(page, /hint 1/i)
  assert.match(await read(page), /1 ∈ R/)
  assert.doesNotMatch(await read(page), /xe =|central/)
  await open(page, /hint 2/i)
  assert.match(await read(page), /xe/)
  assert.doesNotMatch(await read(page), /central|PN =/)
  await open(page, /hint 3/i)
  assert.match(await read(page), /er/)
  assert.ok(await fits(page))
})

test('compare the supplied answer separately, inspect both repairs, and return', async t => {
  const page = await visit(t)
  const box = page.getByRole('textbox', { name: /2\.25/ })
  await box.fill('I only checked that the sum was direct.')
  await open(page, /compare.*printed answer/i)
  assert.match(await read(page), /69.*58/)
  assert.match(await read(page), /intersection/)
  assert.doesNotMatch(await read(page), /QN =|central/)
  await open(page, /solve.*2\.25/i)
  const solution = await read(page)
  assert.match(solution, /xe = ex = x/)
  assert.match(solution, /I = \{0\}/)
  assert.match(solution, /1 = 0/)
  assert.match(solution, /left ideals/)
  assert.match(solution, /QN = N/)
  assert.match(solution, /NP = N/)
  assert.match(solution, /central/)
  assert.match(solution, /\(re, rf\)/)
  assert.match(solution, /\(e, f\)/)
  await page.getByRole('link', { name: /return.*2\.25/i }).press('Enter')
  assert.ok(await focused(box))
  assert.match(await box.inputValue(), /direct/)
  assert.ok(await fits(page))
})

for (const scripts of [true, false]) {
  test('enter on a fresh transfer, work on triples, revisit the matrix and return, scripts ' + scripts, async t => {
    const page = await visit(t, '#practice', scripts, scripts ? 320 : 1280)
    await open(page, /try.*three/i)
    const box = page.getByRole('textbox', { name: /triples/i })
    await box.fill('Can I keep the outside coordinates together?')
    assert.doesNotMatch(await read(page), /\(1, 0, 1\)|QN = N/)
    await open(page, /clue 1/i)
    assert.match(await read(page), /\(1, 1, 1\)/)
    assert.doesNotMatch(await read(page), /\(1, 0, 1\)/)
    await open(page, /clue 2/i)
    await open(page, /check.*triples/i)
    assert.match(await read(page), /\(1, 0, 1\)/)
    assert.match(await read(page), /\(0, 1, 0\)/)
    assert.match(await read(page), /\(a, 0, c\)/)
    assert.doesNotMatch(await read(page), /QN = N/)
    const popup = page.waitForEvent('popup')
    await page.getByRole('link', { name: /matrix.*zero divisors/i }).press('Enter')
    const matrix = await popup
    await matrix.waitForLoadState()
    assert.equal(new URL(matrix.url()).search, '?practice=matrix')
    assert.match(await read(matrix), /matrix attempt/i)
    await matrix.close()
    await page.getByRole('link', { name: /resume.*triples/i }).press('Enter')
    assert.ok(await focused(box))
    assert.match(await box.inputValue(), /outside/)
    await open(page, /compare.*return/i)
    assert.match(await read(page), /QN = N/)
    assert.doesNotMatch(await read(page), /xe = ex = x/)
    assert.ok(await fits(page))
  })
}

test('test necessity for multiplication itself and follow the evidence from the table', async t => {
  const page = await visit(t, '#question')
  await open(page, /solve.*2\.25/i)
  assert.match(await read(page), /\(xs\)f = \(xf\)\(sf\) = 0/)
  await open(page, /sources and proofs/i)
  const { readFile } = require('node:fs/promises')
  for (const [label, expected] of [
    [/exercise record/i, 'R.x2.25.answer'],
    [/printed argument/i, 'ring.split.answer'],
    [/integer witness/i, 'Arche.RingSplitting.zeroWitness'],
    [/matrix witness/i, 'Arche.RingSplitting.matrixFailure'],
    [/coordinate test/i, 'Arche.RingSplitting.separateIff'],
    [/triples solution/i, 'Arche.RingSplitting.triples'],
    [/lean source/i, 'theorem splitOne'],
    [/public import/i, 'import Arche'],
    [/proof guide/i, 'ring_splitting.lean'],
  ]) {
    const link = page.getByRole('link', { name: label })
    assert.equal(await link.getAttribute('target'), '_blank', String(label))
    const body = await readFile(new URL(await link.getAttribute('href'), page.url()), 'utf8')
    assert.ok(body.includes(expected), String(label))
  }
  assert.ok(await fits(page))
})
