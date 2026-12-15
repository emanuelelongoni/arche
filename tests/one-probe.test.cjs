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
  await page.goto(pathToFileURL('library/study/one-probe.html').href)
  return page
}

test('try the one-point proposal, compare sets and groups, and return to the same prediction', async t => {
  const page = await study(t)
  const read = () => page.getByRole('main').innerText()
  const prediction = page.getByRole('textbox', { name: /prediction/i })
  await prediction.fill('One element should be enough.')
  assert.equal(await page.evaluate(() => window.find('parity')), false)
  await page.getByText(/hint 1.*point/i).press('Enter')
  assert.doesNotMatch(await read(), /\(1, 0\)/)
  await page.getByText(/hint 2.*point/i).press('Enter')
  await page.getByText(/test the proposal/i).press('Enter')
  await page.getByText(/\(1, 0\)/).first().waitFor()
  assert.match(await read(), /identity map/i)
  assert.match(await read(), /singleton/i)
  await page.getByRole('link', { name: /return.*prediction/i }).press('Enter')
  assert.equal(await prediction.inputValue(), 'One element should be enough.')
  assert.equal(await prediction.evaluate(box => box === document.activeElement), true)
})
