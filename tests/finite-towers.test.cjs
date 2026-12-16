const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function openTask(t, javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 800 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(3000)
  await page.goto(pathToFileURL('library/study/finite-towers.html').href)
  return page
}

test('try the full question, get help with inclusions and return to the same attempt', async t => {
  const page = await openTask(t)
  const read = () => page.getByRole('main').innerText()
  assert.match(await read(), /strictly increasing/)
  assert.match(await read(), /divisible by both/)
  assert.equal(await page.evaluate(() => window.find('cofinal')), false)
  const answer = page.getByRole('textbox', { name: /first attempt/i })
  await answer.fill('Does size suffice?')
  await page.getByText(/first hint/i).press('Enter')
  await page.getByText(/pair of elements/i).waitFor()
  assert.doesNotMatch(await read(), /cofinal|tower law/i)
  await page.getByText(/second hint/i).press('Enter')
  await page.getByText(/degree three/i).first().waitFor()
  await page.getByRole('link', { name: /inclusions/i }).press('Enter')
  assert.match(page.url(), /#inclusions$/)
  assert.match(await read(), /tower law/i)
  await page.getByRole('link', { name: /back to.*attempt/i }).press('Enter')
  assert.equal(await answer.inputValue(), 'Does size suffice?')
  assert.equal(await answer.evaluate(field => field === document.activeElement), true)
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
})

test('skip familiar material, distinguish the two repairs, and try a fresh tower privately', async t => {
  const page = await openTask(t)
  const read = () => page.getByRole('main').innerText()
  await page.getByRole('radio', { name: /know.*inclusion/i }).check()
  await page.getByText(/second hint/i).press('Enter')
  assert.equal(await page.getByRole('link', { name: /inclusions/i }).count(), 0)
  assert.doesNotMatch(await read(), /cofinal/i)
  await page.getByText(/worked solution/i).press('Enter')
  await page.getByRole('heading', { name: /11\.18/ }).waitFor()
  assert.match(await read(), /one element/i)
  assert.match(await read(), /factorial/i)
  assert.match(await read(), /cofinal/i)
  assert.match(await read(), /generator/i)
  const fresh = page.getByRole('textbox', { name: /another family/i })
  await fresh.fill('Try powers of five.')
  assert.equal(await page.evaluate(() => window.find('powers of three')), false)
  await page.getByText(/compare.*family/i).press('Enter')
  await page.getByText(/powers of three/i).first().waitFor()
  assert.equal(await fresh.inputValue(), 'Try powers of five.')
  await page.getByRole('link', { name: /return.*first attempt/i }).press('Enter')
  assert.equal(await page.getByRole('textbox', { name: /first attempt/i })
    .evaluate(field => field === document.activeElement), true)
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
})

test('without scripting follow the downstream answer and inspect the proof behind each repair', async t => {
  const page = await openTask(t, false)
  await page.getByText(/worked solution/i).press('Enter')
  await page.getByText(/11\.20.*base/i).press('Enter')
  assert.match(await page.getByRole('main').innerText(), /kmn/)
  await page.getByText(/hint .*one polynomial/i).press('Enter')
  assert.doesNotMatch(await page.getByRole('main').innerText(), /choose k = d/i)
  await page.getByText(/check the change of base/i).press('Enter')
  assert.match(await page.getByRole('main').innerText(), /choose k = d/i)
  await page.getByText(/sources and evidence/i).press('Enter')
  for (const [label, expected] of [
    [/printed.*11\.18/i, 'F.x11.18.answer'],
    [/printed.*11\.19/i, 'F.x11.19.answer'],
    [/printed.*11\.20/i, 'F.x11.20.answer'],
    [/inclusion proof/i, 'Arche.FiniteTowers.inclusionTest'],
    [/cubic witness/i, 'Arche.FiniteTowers.missingCubic'],
    [/repair proof/i, 'Arche.FiniteTowers.repair'],
    [/Lean source/i, 'theorem commonMultiples'],
    [/Sage replay/i, '36 ordered inclusion tests passed'],
    [/proof and prerequisite guide/i, 'positiveDirected'],
  ]) {
    const href = await page.getByRole('link', { name: label }).getAttribute('href')
    const text = await require('node:fs/promises').readFile(new URL(href, page.url()), 'utf8')
    assert.ok(text.includes(expected))
  }
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
})
