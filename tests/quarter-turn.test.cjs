const { test } = require('node:test')
const assert = require('node:assert/strict')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, entry = '', javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 720 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(3000)
  await page.goto(pathToFileURL('library/study/quarter-turn.html').href + entry)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, heading) => page.getByText(heading).press('Enter')
async function fits(page) {
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
}

test('try both fields, get help and recover real directions at the original attempt', async t => {
  const page = await open(t)
  const guess = page.getByRole('textbox', { name: /directions/i })
  await guess.fill('Does a complex multiplier help if the arrow stays real?')
  assert.match(await read(page), /J\(x, y\) = \(y, −x\)/)
  assert.match(await read(page), /ℂ²/)
  assert.equal(await page.evaluate(() => window.find('Jv = iv')), false)
  await reveal(page, /hint 1.*coordinate/i)
  assert.doesNotMatch(await read(page), /λ²|Jv = iv/)
  await reveal(page, /hint 2.*zero/i)
  assert.doesNotMatch(await read(page), /\(1, i\)/)
  await reveal(page, /follow the turn/i)
  const text = await read(page)
  assert.match(text, /λ² \+ 1/)
  assert.match(text, /\(1, i\)/)
  assert.match(text, /\(1, −i\)/)
  assert.match(text, /Ju = −w/)
  assert.match(text, /Jw = u/)
  await fits(page)
  await page.getByRole('link', { name: /return.*directions/i }).press('Enter')
  assert.ok(await guess.evaluate(el => el === document.activeElement))
  assert.match(await guess.inputValue(), /arrow stays real/)
})

for (const scripting of [true, false]) {
  test('read the printed answer before any hint or worked calculation, scripts ' +
      (scripting ? 'on' : 'off'), async t => {
    const page = await open(t, '#nine', scripting)
    assert.doesNotMatch(await read(page), /shear|S\(x, y\)/)
    await reveal(page, /compare.*printed/i)
    const printed = await read(page)
    assert.match(printed, /466.*S\(x, y\) = \(x \+ y, y\).*identity I/)
    assert.doesNotMatch(printed, /P⁻¹IP = I|N² = 0/)
    await fits(page)
    await reveal(page, /^Solve exercise 4\.9$/)
    assert.match(await read(page), /P⁻¹IP = I/)
    await fits(page)
  })

  test('Roman 4.9 preserves the independent challenge and the later comparison, scripts ' +
      (scripting ? 'on' : 'off'), async t => {
    const page = await open(t, '#nine', scripting)
    const attempt = page.getByRole('textbox', { name: /candidates/i })
    assert.match(await read(page), /not similar/i)
    assert.doesNotMatch(await read(page), /shear|S\(x, y\)|Jv = iv/)
    await attempt.fill('Can I use different off-diagonal entries?')
    await reveal(page, /hint 1.*polynomial/i)
    assert.doesNotMatch(await read(page), /S\(x, y\)|shear/)
    await reveal(page, /hint 2.*conjugation/i)
    await reveal(page, /^Solve exercise 4\.9$/)
    assert.match(await read(page), /P⁻¹IP = I/)
    assert.doesNotMatch(await read(page), /selected solutions|N² = 0/i)
    await reveal(page, /compare.*printed/i)
    assert.match(await read(page), /466/)
    await reveal(page, /try.*shortest/i)
    assert.doesNotMatch(await read(page), /N² = 0/)
    await reveal(page, /compare.*shortest/i)
    const answer = await read(page)
    assert.match(answer, /N² = 0/)
    assert.match(answer, /mI = t − 1/)
    assert.match(answer, /mS = \(t − 1\)²/)
    assert.doesNotMatch(answer, /Jv = iv/)
    await fits(page)
    assert.match(await attempt.inputValue(), /off-diagonal/)
  })
}

test('direct route, detour and field check without a prior encounter', async t => {
  const page = await open(t)
  await page.getByRole('radio', { name: /know eigenvectors/i }).check()
  assert.doesNotMatch(await read(page), /multiply both entries/i)
  assert.match(await read(page), /K-spectrum/)
  const notes = page.getByRole('textbox', { name: /field report/i })
  await notes.fill('Which field is the root in?')
  const [detour] = await Promise.all([
    page.waitForEvent('popup'),
    page.getByRole('link', { name: /coordinates.*tab/i }).press('Enter')
  ])
  await detour.waitForLoadState()
  assert.match(detour.url(), /coordinates\.html#desks$/)
  await detour.close()
  await reveal(page, /check.*field report/i)
  const text = await read(page)
  assert.match(text, /t² \+ 1/)
  assert.match(text, /J² = −I/)
  assert.match(text, /real eigenvalue/i)
  assert.doesNotMatch(text, /P⁻¹IP = I/)
  await page.getByRole('link', { name: /return.*field report/i }).press('Enter')
  assert.ok(await notes.evaluate(el => el === document.activeElement))
  assert.equal(await notes.inputValue(), 'Which field is the root in?')
  await fits(page)
})

test('inspect printed sources and the exact proof route without leaking a solution', async t => {
  const page = await open(t)
  const { readFile } = require('node:fs/promises')
  await reveal(page, /sources and proofs/i)
  for (const [label, expected] of [
    [/example 4\.11/i, /L\.p175-178\.turn/],
    [/selected answer/i, /L\.x4\.9\.answer/],
    [/two spectra/i, /Arche\.QuarterTurn\.fieldSpectra/],
    [/complex arrows/i, /Arche\.QuarterTurn\.allComplex/],
    [/real plane/i, /Arche\.QuarterTurn\.planeAgain/],
    [/failed inference/i, /Arche\.QuarterTurn\.falseReport/],
    [/minimal polynomials/i, /Arche\.QuarterTurn\.shortest/],
    [/lean source/i, /theorem quadraticMin/],
    [/public import/i, /import Arche/]
  ]) {
    const link = page.getByRole('link', { name: label })
    const body = await readFile(new URL(await link.getAttribute('href'), page.url()), 'utf8')
    assert.match(body, expected, String(label))
  }
  assert.doesNotMatch(await read(page), /P⁻¹IP = I|Jv = iv|N² = 0/)
  await fits(page)
})
