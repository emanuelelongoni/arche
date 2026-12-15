const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

const url = pathToFileURL('library/study/residues.html').href
const read = page => page.getByRole('main').innerText()
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

async function visit(t, javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 640 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  const errors = []
  page.on('pageerror', error => errors.push(error))
  t.after(() => assert.deepEqual(errors, []))
  page.setDefaultTimeout(3000)
  await page.goto(url)
  return page
}

test('diagnose the first broken reading, follow a hint and return to the same attempt', async t => {
  const page = await visit(t)
  assert.match(await read(page), /2\s+5\s+14\s+50/)
  assert.equal(await page.evaluate(() => window.find('23')), false)
  const attempt = page.getByRole('textbox', { name: /readings/i })
  await attempt.fill('I suspect 50. Can I keep it?')
  await page.getByText(/first hint/i).press('Enter')
  assert.match(await read(page), /neighbour/i)
  assert.doesNotMatch(await read(page), /23/)
  await page.getByText(/second hint/i).press('Enter')
  await page.getByText(/compare the readings/i).press('Enter')
  assert.match(await read(page), /50.*27.*23.*14/s)
  await page.getByRole('link', { name: /return to the readings/i }).first().press('Enter')
  assert.equal(await attempt.evaluate(el => el === document.activeElement), true)
  assert.match(await attempt.inputValue(), /keep/)
  await fits(page)
})

test('take the direct route from the whole task to both inverses, and back from the cone', async t => {
  for (const scripting of [true, false]) {
    const page = await visit(t, scripting)
    await page.getByRole('link', { name: /skip.*challenge/i }).press('Enter')
    assert.match(page.url(), /#challenge$/)
    await page.getByText(/whole exercise/i).press('Enter')
    const whole = await read(page)
    assert.match(whole, /VIII\.1\.19.*unit.*local domain.*discrete valuation/s)
    assert.doesNotMatch(whole, /divide.*difference/i)
    const notes = page.getByRole('textbox', { name: /digits/i })
    await notes.fill('What determines the third digit?')
    await page.getByText(/digit hint 1/i).press('Enter')
    assert.doesNotMatch(await read(page), /divide.*difference/i)
    await page.getByText(/digit hint 2/i).press('Enter')
    await page.getByText(/solve.*parts 1 and 2/i).press('Enter')
    const proof = await read(page)
    for (const term of [/bounded/i, /quotient/i, /recover.*readings/i, /recover.*digits/i, /2, 1, 2, 1/]) {
      assert.match(proof, term)
    }
    await page.getByRole('link', { name: /visit.*cone/i }).press('Enter')
    await page.getByText(/follow the map/i).press('Enter')
    assert.match(await read(page), /unique.*coordinate/is)
    await page.getByRole('link', { name: /return to your digits/i }).first().press('Enter')
    assert.equal(await notes.inputValue(), 'What determines the third digit?')
    await fits(page)
  }
})

test('change the base, compare divisibility systems and inspect the handoff offline', async t => {
  for (const scripting of [true, false]) {
    const page = await visit(t, scripting)
    await page.getByRole('link', { name: /try.*practice/i }).press('Enter')
    await page.getByRole('textbox', { name: /practice/i }).fill('What if the digit is zero?')
    await page.getByText(/practice hint 1/i).press('Enter')
    await page.getByText(/practice hint 2/i).press('Enter')
    assert.doesNotMatch(await read(page), /1, 1, 5, 13/)
    await page.getByText(/practice solution/i).press('Enter')
    assert.match(await read(page), /1, 1, 5, 13/)
    await page.getByText(/compare the systems/i).press('Enter')
    assert.match(await read(page), /p \+ 1.*coprime.*cofinal/is)
    const fieldTab = page.waitForEvent('popup')
    await page.getByRole('link', { name: /field question/i }).press('Enter')
    const fields = await fieldTab
    await fields.waitForLoadState()
    assert.match(fields.url(), /finite-towers.html#attempt$/)
    assert.match(await read(fields), /11\.19/)
    await fields.close()
    assert.match(await page.getByRole('textbox', { name: /practice/i }).inputValue(), /zero/)
    await page.getByText(/inspect.*evidence/i).press('Enter')
    assert.match(await read(page), /digitsEquiv.*restrict/is)
    const evidence = await page.getByRole('link', { name: /lean source/i }).getAttribute('href')
    assert.match(evidence, /Residues\.lean$/)
    await page.getByRole('link', { name: /back to the slip/i }).press('Enter')
    assert.match(page.url(), /#slip$/)
    await fits(page)
  }
})
