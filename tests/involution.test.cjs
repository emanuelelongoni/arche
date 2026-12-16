const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function visit(t, anchor = '', scripts = true, width = 320) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ viewport: { width, height: 700 }, javaScriptEnabled: scripts, offline: true })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(3000)
  await page.goto(pathToFileURL('library/study/involution.html').href + anchor)
  return page
}
const read = page => page.getByRole('main').innerText()
const open = (page, label) => page.getByText(label).press('Enter')
const fits = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)
const focused = box => box.evaluate(el => document.activeElement === el)

test('attempt the printed task before seeing any repair or answer', async t => {
  const page = await visit(t)
  const box = page.getByRole('textbox', { name: /correspondence/i })
  const prompt = await read(page)
  assert.match(prompt, /2Q − I/)
  assert.match(prompt, /bijection/)
  assert.doesNotMatch(prompt, /2 ≠ 0|2 = 0|square.zero|characteristic|two-element|vanishes|J \+ I/)
  assert.equal(await page.evaluate(() => window.find('2 = 0')), false)
  await box.fill('Is the reverse unique?')
  await open(page, /hint 1.*operator/i)
  assert.doesNotMatch(await read(page), /J \+ I|2 ≠ 0/)
  await open(page, /hint 2.*back/i)
  assert.match(await read(page), /J \+ I/)
  assert.doesNotMatch(await read(page), /characteristic/)
  await open(page, /hint 3.*test/i)
  assert.match(await read(page), /1 \+ 1 = 0/)
  assert.doesNotMatch(await read(page), /f\(g\(J\)\)|g\(f\(Q\)\)/)
  await open(page, /solve.*7\.23/i)
  const solution = await read(page)
  assert.match(solution, /f\(g\(J\)\)/)
  assert.match(solution, /g\(f\(Q\)\)/)
  assert.match(solution, /2 ≠ 0/)
  assert.match(solution, /one involution/i)
  assert.match(solution, /two idempotents/i)
  assert.ok(await fits(page))
  await page.getByRole('link', { name: /revisit.*correspondence/i }).press('Enter')
  assert.ok(await focused(box))
  assert.equal(await box.inputValue(), 'Is the reverse unique?')
})

for (const scripts of [true, false]) {
  test('start on the plane, try two fields, then return via the field exercise, scripts ' + scripts, async t => {
    const page = await visit(t, '#plane', scripts, scripts ? 320 : 1280)
    await open(page, /try.*plane/i)
    const plane = page.getByRole('textbox', { name: /plane/i })
    await plane.fill('Keep the upper right entry nonzero.')
    assert.doesNotMatch(await read(page), /g\(J\)\(a, b\)|N² = 0/)
    await open(page, /hint 1.*plane/i)
    assert.match(await read(page), /\(0, 1\)/)
    assert.doesNotMatch(await read(page), /N² = 0/)
    await open(page, /hint 2.*plane/i)
    assert.match(await read(page), /J \+ I/)
    await open(page, /check.*plane/i)
    const proof = await read(page)
    assert.match(proof, /a \+ tb.*−b/)
    assert.match(proof, /exact order two/i)
    assert.match(proof, /g\(J\)\(a, b\)/)
    assert.match(proof, /\(tb, 0\)/)
    assert.match(proof, /N² = 0/)
    assert.doesNotMatch(proof, /g\(f\(Q\)\)/)
    const popup = page.waitForEvent('popup')
    await page.getByRole('link', { name: /four-element field/i }).press('Enter')
    const field = await popup
    await field.waitForLoadState()
    assert.equal(new URL(field.url()).hash, '#return')
    await open(field, /check.*involution/i)
    assert.match(await read(field), /N\(z\) = z² \+ z/)
    await field.close()
    await page.getByRole('link', { name: /resume.*plane/i }).press('Enter')
    assert.ok(await focused(plane))
    assert.equal(await plane.inputValue(), 'Keep the upper right entry nonzero.')
    assert.ok(await fits(page))
  })
}

test('the field reader returns to the general result and compares the selected answer separately', async t => {
  const page = await visit(t)
  await page.goto(pathToFileURL('library/study/swap-field.html').href + '#return')
  const note = page.getByRole('textbox', { name: /involution test/i })
  await note.fill('Does the numerator always work?')
  const popup = page.waitForEvent('popup')
  await page.getByRole('link', { name: /general exercise/i }).press('Enter')
  const back = await popup
  await back.waitForLoadState()
  assert.match(await read(back), /bijection/)
  assert.doesNotMatch(await read(back), /2 = 0/)
  await open(back, /compare.*selected answer/i)
  assert.match(await read(back), /475/)
  assert.match(await read(back), /injectiv/i)
  assert.doesNotMatch(await read(back), /one involution/i)
  await open(back, /compare.*selected answer/i)
  await open(back, /try.*dimension/i)
  await open(back, /test.*two pieces/i)
  assert.match(await read(back), /Ju = u/)
  assert.match(await read(back), /Jw = −w/)
  assert.match(await read(back), /N² = 0/)
  assert.match(await read(back), /I \+ N/)
  assert.ok(await fits(back))
  await back.close()
  await page.getByRole('link', { name: /resume.*involution test/i }).press('Enter')
  assert.ok(await focused(note))
  assert.equal(await note.inputValue(), 'Does the numerator always work?')
})

test('inspect the prompt, selected solution, line and both returns without private sources', async t => {
  const page = await visit(t, '#question', false)
  const { readFile } = require('node:fs/promises')
  await open(page, /sources and proofs/i)
  for (const [label, expected] of [
    [/exercise record/i, 'L.x7.23.answer'],
    [/printed task/i, 'x.lin.swap.involution'],
    [/answer record/i, 'lin.involution.answer'],
    [/line obstruction/i, 'Arche.Involution.lineObstruction'],
    [/two inverse laws/i, 'Arche.Involution.bijection'],
    [/square-zero proof/i, 'Arche.Involution.translation'],
    [/plane solution/i, 'Arche.Involution.plane'],
    [/lean source/i, 'theorem forwardSquare'],
    [/public import/i, 'import Arche'],
    [/proof guide/i, 'involution.lean'],
  ]) {
    const link = page.getByRole('link', { name: label })
    assert.equal(await link.getAttribute('target'), '_blank', String(label))
    const body = await readFile(new URL(await link.getAttribute('href'), page.url()), 'utf8')
    assert.ok(body.includes(expected), String(label))
  }
  assert.ok(await fits(page))
})

test('reading the selected answer first still leads back to a live attempt', async t => {
  const page = await visit(t)
  const box = page.getByRole('textbox', { name: /correspondence/i })
  await box.fill('I divided by two here.')
  await open(page, /compare.*selected answer/i)
  await page.getByRole('link', { name: /return.*attempt/i }).press('Enter')
  assert.ok(await focused(box))
  assert.equal(await box.inputValue(), 'I divided by two here.')
  assert.doesNotMatch(await read(page), /g\(f\(Q\)\)|N² = 0/)
})

for (const scripts of [true, false]) {
  test('inspect the local source and resume the same proof, scripts ' + scripts, async t => {
    const page = await visit(t, '#question', scripts)
    const proof = page.getByRole('textbox', { name: /correspondence/i })
    const note = 'I still need to account for the field.'
    await proof.fill(note)
    await open(page, /sources and proofs/i)
    const popup = page.waitForEvent('popup')
    await page.getByRole('link', { name: /exercise record/i }).press('Enter')
    const source = await popup
    await source.waitForLoadState()
    assert.match(await source.locator('body').innerText(), /L\.x7\.23\.answer/)
    await source.close()
    await page.getByRole('link', { name: /back.*first attempt/i }).press('Enter')
    assert.ok(await focused(proof))
    assert.equal(await proof.inputValue(), note)
    assert.doesNotMatch(await read(page), /g\(f\(Q\)\)|N² = 0/)
  })
}
