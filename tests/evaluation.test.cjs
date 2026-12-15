// Run from the checkout root with Playwright as in library/study/README.md.
const assert = require('node:assert/strict')
const { test } = require('node:test')
const { readFile } = require('node:fs/promises')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function openQuestion(t, javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 760 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(3000)
  await page.goto(pathToFileURL('library/study/evaluation.html').href)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('select a card before a beat, try the identity family and check both inverse equations', async t => {
  const page = await openQuestion(t)
  const attempt = page.getByRole('textbox', { name: /own rule/i })
  assert.match(await read(page), /draft/i)
  assert.equal(await page.getByRole('row').count(), 3)
  await attempt.fill('First beat of Blue is on?')
  assert.equal(await page.evaluate(() => window.find('evaluation')), false)
  await reveal(page, /hint 1.*card/i)
  assert.match(await read(page), /row/i)
  assert.doesNotMatch(await read(page), /evaluation|uncurry/i)
  await reveal(page, /hint 2.*identity/i)
  assert.match(await read(page), /id.*h.*h/)
  assert.doesNotMatch(await read(page), /ev\(h, b\)/)
  await reveal(page, /compare your rule/i)
  const solution = await read(page)
  assert.match(solution, /Blue.*off.*on/i)
  assert.match(solution, /ev\(h, b\) = h\(b\)/)
  assert.match(solution, /U\(K\(f\)\) = f/)
  assert.match(solution, /K\(U\(g\)\) = g/)
  assert.match(solution, /unique/i)
  await page.getByRole('img', { name: /A × B.*E × B.*C/ }).waitFor()
  await fits(page)
  await page.getByRole('link', { name: /return.*own rule/i }).press('Enter')
  assert.ok(await attempt.evaluate(box => box === document.activeElement))
  assert.equal(await attempt.inputValue(), 'First beat of Blue is on?')
})

test('skip rehearsal, test the empty case, then defeat an arbitrary code without opening the first solution', async t => {
  const page = await openQuestion(t)
  await page.getByRole('radio', { name: /know function/i }).press('Space')
  assert.doesNotMatch(await read(page), /Amber|Blue|visitor|rehearsal chart/i)
  const attempt = page.getByRole('textbox', { name: /boundary/i })
  await attempt.fill('Could a different coding work?')
  assert.match(await read(page), /finite sets/i)
  assert.match(await read(page), /countable/i)
  assert.equal(await page.evaluate(() => window.find('diagonal')), false)
  await reveal(page, /hint 1.*empty/i)
  assert.doesNotMatch(await read(page), /singleton|diagonal/i)
  await reveal(page, /hint 2.*name/i)
  assert.match(await read(page), /singleton/i)
  assert.doesNotMatch(await read(page), /diagonal/i)
  await reveal(page, /hint 3.*list/i)
  await reveal(page, /solve.*boundary/i)
  const solution = await read(page)
  assert.match(solution, /one empty (function|card)/i)
  assert.match(solution, /finite.*product/i)
  assert.match(solution, /d\(n\).*flip/)
  assert.match(solution, /d\(k\).*flip/)
  assert.doesNotMatch(solution, /Amber|Blue|visitor|K\(U\(g\)\)/)
  await fits(page)
  await page.getByRole('link', { name: /return.*boundary/i }).press('Enter')
  assert.ok(await attempt.evaluate(box => box === document.activeElement))
  assert.equal(await attempt.inputValue(), 'Could a different coding work?')
})

test('without scripts a reader can return from topology and check the parameter order', async t => {
  const page = await openQuestion(t, false)
  const note = page.getByRole('textbox', { name: /order/i })
  await note.fill('Does the point arrive first?')
  const [detour] = await Promise.all([
    page.waitForEvent('popup'),
    page.getByRole('link', { name: /inverse images/i }).press('Enter')
  ])
  await detour.getByRole('heading', { name: /backwards/i }).waitFor()
  await detour.close()
  assert.doesNotMatch(await read(page), /g\(z\)\(x\)|diagonal|ev\(h, b\)/)
  await reveal(page, /hint 1.*input/i)
  await reveal(page, /hint 2.*pair/i)
  await reveal(page, /check.*order/i)
  const answer = await read(page)
  assert.match(answer, /g\(z\)\(x\)/)
  assert.match(answer, /continuous reader H × X → Y/i)
  assert.match(answer, /continuous family Z → H/i)
  assert.doesNotMatch(answer, /diagonal|ev\(h, b\)/)
  await fits(page)
  await page.getByRole('link', { name: /return.*order/i }).press('Enter')
  assert.ok(await note.evaluate(box => box === document.activeElement))
  assert.equal(await note.inputValue(), 'Does the point arrive first?')
})

test('follow the exact draft arguments, printed passages and scoped evidence offline', async t => {
  const page = await openQuestion(t)
  assert.doesNotMatch(await read(page), /Arche\.Evaluation|cat\.exponentials/)
  await reveal(page, /sources and evidence/i)
  for (const [label, expected] of [
    [/inverse proof/i, 'Arche.Evaluation.trips'],
    [/unique family proof/i, 'Arche.Evaluation.setReader'],
    [/empty rehearsal/i, 'Arche.Evaluation.silent'],
    [/finite proof/i, 'Arche.Evaluation.finiteReader'],
    [/count witness/i, 'Arche.Evaluation.countFailure'],
    [/log solution/i, 'Arche.Evaluation.logbook'],
    [/source map/i, 'S.p176-179.diagonal'],
    [/guide/i, 'M020/S.p164-167'],
    [/lean source/i, 'theorem noListing'],
    [/finite replay/i, '16 charts'],
  ]) {
    const link = page.getByRole('link', { name: label })
    const body = await readFile(new URL(await link.getAttribute('href'), page.url()), 'utf8')
    assert.ok(body.includes(expected), String(label))
  }
  await fits(page)
})

test('the short proof still shows the triangle and both checks when the rehearsal is skipped', async t => {
  const page = await openQuestion(t)
  await page.getByRole('radio', { name: /know function/i }).press('Space')
  await reveal(page, /compare your rule/i)
  const proof = await read(page)
  assert.match(proof, /ev\(h, b\) = h\(b\)/)
  assert.match(proof, /U\(K\(f\)\) = f/)
  assert.match(proof, /K\(U\(g\)\) = g/)
  assert.doesNotMatch(proof, /Amber|Blue|visitor/)
  assert.equal(await page.evaluate(() => window.find('visitor')), false)
  await page.getByRole('img', { name: /A × B.*E × B.*C/ }).waitFor()
  await page.getByRole('radio', { name: /try.*rehearsal/i }).press('Space')
  assert.match(await read(page), /visitor/)
  await fits(page)
})
