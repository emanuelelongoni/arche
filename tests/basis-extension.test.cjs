const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function study(t, javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 720 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(3000)
  await page.goto(pathToFileURL('library/study/basis-extension.html').href)
  return page
}

test('try the three readings, locate the conflict and keep the original prediction', async t => {
  const page = await study(t)
  const read = () => page.getByRole('main').innerText()
  const prediction = page.getByRole('textbox', { name: /prediction/i })
  await prediction.fill('Two east and one north, or a diagonal and one east?')
  assert.equal(await page.evaluate(() => window.find('2x + 3y')), false)
  await page.getByText(/hint 1.*walk/i).press('Enter')
  assert.doesNotMatch(await read(), /2 \+ 3 = 5/)
  await page.getByText(/hint 2.*diagonal/i).press('Enter')
  assert.doesNotMatch(await read(), /2x \+ 3y/)
  await page.getByText(/compare.*readings/i).press('Enter')
  assert.match(await read(), /2 \+ 3 = 5/)
  assert.match(await read(), /2x \+ 3y/)
  assert.match(await read(), /2\(x − y\) \+ 5y/)
  assert.match(await read(), /\(1, 1\).*7/)
  await page.getByRole('link', { name: /return.*prediction/i }).press('Enter')
  assert.equal(await prediction.inputValue(), 'Two east and one north, or a diagonal and one east?')
  assert.equal(await prediction.evaluate(box => box === document.activeElement), true)
})

test('skip the survey, derive the arbitrary extension and return from the two-summand proof', async t => {
  const page = await study(t)
  const read = () => page.getByRole('main').innerText()
  await page.getByRole('radio', { name: /know coordinates/i }).check()
  assert.doesNotMatch(await read(), /T\(e\)|xe \+ yn|diagonal reading/)
  assert.match(await read(), /field K/i)
  const attempt = page.getByRole('textbox', { name: /extension/i })
  await attempt.fill('Does the support change when two vectors cancel?')
  await page.getByText(/proof.*extension/i).press('Enter')
  assert.match(await read(), /union.*support/i)
  assert.match(await read(), /uniqueness/i)
  await page.getByText(/join.*bases/i).press('Enter')
  assert.match(await read(), /U ∩ W = \{0\}/)
  assert.match(await read(), /F\(u \+ w\) = f\(u\) \+ g\(w\)/)
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
  await page.getByRole('link', { name: /return.*extension/i }).press('Enter')
  assert.equal(await attempt.evaluate(box => box === document.activeElement), true)
  assert.equal(await attempt.inputValue(), 'Does the support change when two vectors cancel?')
})

test('solve the coefficient problem straight from chapter three without scripts', async t => {
  const page = await study(t, false)
  const read = () => page.getByRole('main').innerText()
  const notes = page.getByRole('textbox', { name: /functional/i })
  await notes.fill('What if the chosen index is absent?')
  assert.doesNotMatch(await read(), /Kronecker|T\(d\) = 2/)
  await page.getByText(/hint 1.*single/i).press('Enter')
  assert.doesNotMatch(await read(), /δ|Kronecker/)
  await page.getByText(/hint 2.*support/i).press('Enter')
  await page.getByText(/solve.*coefficient/i).press('Enter')
  assert.match(await read(), /Kronecker/)
  assert.match(await read(), /outside.*support/i)
  assert.doesNotMatch(await read(), /T\(d\) = 2/)
  await page.getByRole('link', { name: /return.*functional/i }).press('Enter')
  assert.equal(await notes.evaluate(box => box === document.activeElement), true)
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
})

test('inspect the two-summand evidence without opening either worked answer', async t => {
  const page = await study(t)
  const { readFile } = require('node:fs/promises')
  await page.getByText(/sources and evidence/i).press('Enter')
  for (const [label, expected] of [
    [/join.*proof/i, 'Arche.BasisExtension.concatenate'],
    [/restriction proof/i, 'Arche.BasisExtension.glue'],
    [/extension proof/i, 'Arche.BasisExtension.uniqueExtension'],
    [/lean source/i, 'theorem existsExtension'],
    [/roman.*2\.33/i, 'L.p105-108.direct']
  ]) {
    const link = page.getByRole('link', { name: label })
    const body = await readFile(new URL(await link.getAttribute('href'), page.url()), 'utf8')
    assert.ok(body.includes(expected), String(label))
  }
  assert.equal(await page.evaluate(() => window.find('2x + 3y')), false)
  assert.equal(await page.evaluate(() => window.find('Kronecker')), false)
})
