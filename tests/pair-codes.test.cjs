// Run from the checkout root with Playwright as in library/study/README.md.
const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function openDial(t, javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 750 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(3000)
  await page.goto(pathToFileURL('library/study/pair-codes.html').href)
  return page
}

test('try a dial setting, check the two readings, return to the same attempt', async t => {
  const page = await openDial(t)
  const read = () => page.getByRole('main').innerText()
  assert.match(await read(), /draft/i)
  assert.equal(await page.getByRole('row').count(), 5)
  const attempt = page.getByRole('textbox', { name: /prediction/i })
  await attempt.fill('Will West leave only the right light on?')
  assert.equal(await page.evaluate(() => window.find('East is the only')), false)
  await page.getByText(/check the dial/i).press('Enter')
  await page.getByText(/East is the only/).waitFor()
  await page.getByRole('link', { name: /return.*prediction/i }).press('Enter')
  assert.equal(await attempt.inputValue(), 'Will West leave only the right light on?')
  assert.equal(await attempt.evaluate(field => field === document.activeElement), true)
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
})

test('diagnose the rewired dial before choosing a hint or revealing both failures', async t => {
  const page = await openDial(t)
  const read = () => page.getByRole('main').innerText()
  assert.match(await read(), /right lamp.*copies the left/i)
  assert.equal(await page.evaluate(() => window.find('North and East both give')), false)
  const attempt = page.getByRole('textbox', { name: /diagnosis/i })
  await attempt.fill('I can still turn it north.')
  await page.getByText(/hint 1.*lamp/i).press('Enter')
  await page.getByText(/cover the old/i).waitFor()
  assert.doesNotMatch(await read(), /North and East both give/)
  await page.getByText(/hint 2.*lamp/i).press('Enter')
  await page.getByText(/separate the two/i).waitFor()
  await page.getByText(/check the wiring/i).press('Enter')
  await page.getByText(/North and East both give/).waitFor()
  assert.match(await read(), /existence fails/i)
  assert.match(await read(), /uniqueness fails/i)
  await page.getByRole('link', { name: /return.*diagnosis/i }).press('Enter')
  assert.equal(await attempt.inputValue(), 'I can still turn it north.')
  assert.equal(await attempt.evaluate(field => field === document.activeElement), true)
})

test('either entry keeps the pairing equations and both round trips', async t => {
  const page = await openDial(t)
  const read = () => page.getByRole('main').innerText()
  await page.getByRole('img', { name: /S.*P.*X.*Y/ }).waitFor()
  assert.match(await read(), /list of cues/i)
  await page.getByRole('radio', { name: /know.*composition/i }).press('Space')
  assert.doesNotMatch(await read(), /list of cues/i)
  assert.match(await read(), /p₁ ∘ u = a/)
  assert.match(await read(), /p₂ ∘ u = b/)
  await page.getByText(/compare the two products/i).press('Enter')
  await page.getByRole('heading', { name: /round trips/i }).waitFor()
  assert.match(await read(), /g ∘ f = idP/)
  assert.match(await read(), /f ∘ g = idQ/)
  assert.match(await read(), /terminal object/i)
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
  await page.getByRole('link', { name: /back.*dial/i }).press('Enter')
  assert.equal(await page.getByRole('textbox', { name: /prediction/i })
    .evaluate(field => field === document.activeElement), true)
})

test('Smith’s separate challenge can be attempted offline without opening the comparison', async t => {
  const page = await openDial(t, false)
  const read = () => page.getByRole('main').innerText()
  const attempt = page.getByRole('textbox', { name: /argument/i })
  await attempt.fill('Use the readings as instructions.')
  assert.doesNotMatch(await read(), /round trips|same two instructions/i)
  await page.getByText(/hint 1.*arrows/i).press('Enter')
  await page.getByText(/hint 2.*arrows/i).press('Enter')
  await page.getByText(/solve the challenge/i).press('Enter')
  await page.getByText(/same two instructions/i).waitFor()
  assert.doesNotMatch(await read(), /round trips/i)
  await page.getByRole('link', { name: /return.*argument/i }).press('Enter')
  assert.equal(await attempt.evaluate(field => field === document.activeElement), true)
})

test('the reader can inspect both sources, the proofs and the repaired wiring offline', async t => {
  const page = await openDial(t)
  const { readFile } = require('node:fs/promises')
  await page.getByText(/sources and evidence/i).press('Enter')
  for (const [label, expected] of [
    [/comparison proof/i, 'Arche.PairCodes.comparison'],
    [/dial translation/i, 'Arche.PairCodes.theatre'],
    [/rewired witness/i, 'Arche.PairCodes.rewired'],
    [/smith.*solution/i, 'Arche.Lessons.Category.JointlyMonic.projections_jointly_monic'],
    [/source map/i, 'S.p132-135.q01.answer'],
    [/lean source/i, 'theorem comparison'],
  ]) {
    const link = page.getByRole('link', { name: label })
    const body = await readFile(new URL(await link.getAttribute('href'), page.url()), 'utf8')
    assert.ok(body.includes(expected), String(label))
  }
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
})
