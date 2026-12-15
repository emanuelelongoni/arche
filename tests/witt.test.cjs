const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

const url = pathToFileURL('library/study/witt.html').href
const read = page => page.getByRole('main').innerText()
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

async function visit(t, options = {}) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ viewport: { width: 320, height: 640 }, ...options })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  const errors = []
  page.on('pageerror', error => errors.push(error))
  t.after(() => assert.deepEqual(errors, []))
  page.setDefaultTimeout(2500)
  return page
}

test('try the intact quotient problem before seeing hints and return from the exponent test', async t => {
  const page = await visit(t)
  await page.goto(url)
  const question = await read(page)
  assert.match(question, /d < n/)
  assert.match(question, /Φ.*divides/s)
  assert.doesNotMatch(question, /d ∣ n|V\.2\.13|divisor list/i)
  const attempt = page.getByRole('textbox', { name: /quotient/i })
  await attempt.fill('Can the two numbers share a prime?')
  await page.getByText(/first hint/i).press('Enter')
  assert.match(await read(page), /exponents/)
  await page.getByRole('link', { name: /exponent test/i }).press('Enter')
  await page.getByText(/recall the result/i).press('Enter')
  assert.match(await read(page), /V\.2\.13/)

  await page.getByRole('link', { name: /return.*quotient/i }).first().press('Enter')
  assert.equal(await attempt.evaluate(el => el === document.activeElement), true)
  assert.match(await attempt.inputValue(), /prime/)
  await page.getByText(/second hint/i).press('Enter')
  assert.match(await read(page), /polynomial/i)
  assert.equal(await page.evaluate(() => window.find('unused indices')), false)
  await page.getByText(/quotient solution/i).press('Enter')
  assert.match(await read(page), /unused indices/i)
  await fits(page)
})

test('withdrawing VII.5.13 interrupts the deduction but leaves the five demands and attempt intact', async t => {
  const page = await visit(t)
  await page.goto(url)
  await page.getByRole('link', { name: /whole ring/i }).press('Enter')
  assert.match(page.url(), /#whole$/)
  const task = await read(page)
  for (const term of [/prime power/i, /centraliser/i, /class equation/i, /n = 1/, /commutative/i]) {
    assert.match(task, term)
  }
  const attempt = page.getByRole('textbox', { name: /ring problem/i })
  await attempt.fill('What happens to each summand?')
  const answer = page.getByText(/solve part 4/i)
  await answer.press('Enter')
  assert.match(await read(page), /subtract/i)
  await page.getByText(/quotient solution/i).evaluate(el => el.closest('details').remove())
  assert.match(await read(page), /missing VII\.5\.13.*summand/is)
  assert.doesNotMatch(await read(page), /subtract|solve part 4/i)
  assert.equal(await attempt.inputValue(), 'What happens to each summand?')
  assert.match(await read(page), /commutative/i)
  await fits(page)
})

test('change the denominator, then return to the ring with the size bound and both methods distinct', async t => {
  for (const javaScriptEnabled of [true, false]) {
    const page = await visit(t, { javaScriptEnabled })
    await page.goto(url)
    await page.getByText(/size solution/i).press('Enter')
    assert.match(await read(page), /same ray/)
    await page.getByRole('textbox', { name: /change of base/i }).fill('What if the indices agree?')
    await page.getByText(/practice hint 1/i).press('Enter')
    await page.getByText(/practice hint 2/i).press('Enter')
    assert.doesNotMatch(await read(page), /21/)
    await page.getByText(/practice solution/i).press('Enter')
    assert.match(await read(page), /21/)
    await page.getByRole('link', { name: /back to the ring/i }).press('Enter')
    assert.match(page.url(), /#ring$/)
    await page.getByText(/follow the references/i).press('Enter')
    const trail = await read(page)
    for (const term of [/III\.2\.11/, /IV\.2\.17/, /VII\.5\.16/, /64/, /prime divisor/i]) {
      assert.match(trail, term)
    }
    await page.getByText(/inspect the evidence/i).press('Enter')
    assert.match(await read(page), /quotientFactor/)
    await page.getByRole('checkbox').press('Space')
    assert.match(await read(page), /missing VII\.5\.13/i)
    assert.doesNotMatch(await read(page), /solve part 4|practice solution/i)
    await page.getByRole('checkbox').press('Space')
    assert.match(await read(page), /solve part 4/i)
    await fits(page)
  }
})

test('the nonzero convention is visible before using the field and the unit group', async t => {
  const page = await visit(t)
  await page.goto(url + '#whole')
  const task = await read(page)
  assert.match(task, /0 ≠ 1[\s\S]*prime power/)
  assert.match(task, /III\.1\.13/)
  assert.match(task, /III\.1\.14/)
  assert.doesNotMatch(task, /0 = 1/)
  await page.getByText(/try the zero ring/i).press('Enter')
  const trial = await read(page)
  assert.match(trial, /0 = 1/)
  assert.match(trial, /no nonzero element/i)
  assert.match(trial, /centre.*field/is)
  await fits(page)
})
