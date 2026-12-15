const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

test('compare gluing data, leave for either argument, and return to the same unanswered question', async t => {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ viewport: { width: 320, height: 720 } })
  page.context().setDefaultTimeout(2500)
  await page.goto(pathToFileURL('library/study/gluing.html').href)
  const attempt = page.getByRole('textbox', { name: /comparison/i })
  await attempt.fill('Where could a second map disagree?')
  const search = term => page.evaluate(s => window.find(s), term)
  assert.equal(await search('representative'), false)
  await page.getByText(/hint/i).first().press('Enter')
  assert.equal(await search('representative'), false)

  for (const [subject, section, question] of [
    [/direct sum/i, '#sum', /two teams/i],
    [/pushout/i, '#glue', /join two pairs/i],
  ]) {
    const popup = page.waitForEvent('popup')
    await page.getByRole('link', { name: subject }).press('Enter')
    const lesson = await popup
    await lesson.getByRole('heading', { name: question }).waitFor()
    assert.equal(new URL(lesson.url()).hash, section)
    await lesson.close()
    await page.getByRole('link', { name: /return.*comparison/i }).press('Enter')
    assert.ok(await attempt.evaluate(el => document.activeElement === el))
    assert.equal(await attempt.inputValue(), 'Where could a second map disagree?')
  }

  await page.getByText(/compare the arguments/i).press('Enter')
  const body = await page.getByRole('main').innerText()
  assert.match(body, /joined basis/i)
  assert.match(body, /representative/i)
  assert.match(body, /a ∘ f = b ∘ g/)
  await page.getByText(/evidence/i).press('Enter')
  for (const name of ['lin.maps.glue.proof', 'top.limits.pushout.factor.proof', 'tech.carry-over-by-analogy']) {
    assert.equal(await page.locator(`a[href$="/${name}.yaml"]`).isVisible(), true)
  }
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
})
