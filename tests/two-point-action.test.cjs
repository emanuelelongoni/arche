// Run from the repository root with Playwright and its Chromium browser.
const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

test('a reader can compare a toggle with a stuck switch, then inspect the argument', async t => {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ viewport: { width: 320, height: 750 } })
  page.setDefaultTimeout(3000)
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  await page.goto(pathToFileURL('library/study/two-point-action.html').href)
  const read = () => page.getByRole('main').innerText()
  assert.match(await read(), /draft/i)
  assert.doesNotMatch(await read(), /fails|TwoPointAction/)
  const attempt = page.getByRole('textbox', { name: /prediction/i })
  await attempt.fill('What happens starting on?')
  const result = () => page.getByRole('status').innerText()
  await page.getByRole('button', { name: /toggle/i }).press('Enter')
  assert.match(await result(), /off → on → off/i)
  assert.match(await result(), /on → off → on/i)
  await page.getByRole('button', { name: /stuck/i }).press('Space')
  assert.match(await result(), /off → on → on/i)
  assert.match(await result(), /composition fails/i)
  await page.getByText(/worked solution/i).press('Enter')
  assert.match(await read(), /h ≫ g/)
  await page.getByText(/inspect.*evidence/i).press('Enter')
  assert.match(await read(), /TwoPointAction\.translation/)
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
  await page.getByRole('link', { name: /return.*prediction/i }).press('Enter')
  assert.equal(await attempt.inputValue(), 'What happens starting on?')
  assert.equal(await attempt.evaluate(field => field === document.activeElement), true)
})

test('the offline solution points to both calculations and the Lean source', async t => {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled: false })
  page.setDefaultTimeout(3000)
  await page.goto(pathToFileURL('library/study/two-point-action.html').href)
  await page.getByText(/worked solution/i).press('Enter')
  assert.match(await page.getByRole('main').innerText(), /off → on → on/i)
  await page.getByText(/inspect.*evidence/i).press('Enter')
  for (const [label, expected] of [
    [/toggle example/i, 'Arche.TwoPointAction.toggle'],
    [/stuck.*solution/i, 'Arche.TwoPointAction.stuckFails'],
    [/Lean source/i, 'theorem translation'],
  ]) {
    const href = await page.getByRole('link', { name: label }).getAttribute('href')
    const text = await require('node:fs/promises').readFile(new URL(href, page.url()), 'utf8')
    assert.ok(text.includes(expected))
  }
})
