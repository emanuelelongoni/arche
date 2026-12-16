const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, entry, javaScriptEnabled = false) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ offline: true, javaScriptEnabled, viewport: { width: 320, height: 710 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(3000)
  await page.goto(pathToFileURL('library/study/product-swap.html').href + '#' + entry)
  return page
}

const read = page => page.getByRole('main').innerText()
const key = (page, name) => page.getByText(name).press('Enter')
async function back(page, name, note, attempt) {
  await page.getByRole('link', { name }).press('Enter')
  assert.equal(await note.evaluate(n => n === document.activeElement), true)
  assert.equal(await note.inputValue(), attempt)
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
}

test('try both Smith prompts before help, then check the cost of dropping each test', async t => {
  const page = await open(t, 'readings', true)
  const cold = await read(page)
  assert.match(cold, /p₁ ∘ u = p₁ ∘ v.*p₂ ∘ u = p₂ ∘ v[\s\S]*q₁.*Q → Y.*q₂.*Q → X/)
  assert.doesNotMatch(cold, /q₁ ∘ f = p₂|North and East|jointly monic/)
  assert.equal(await page.evaluate(() => window.find('jointly monic')), false)
  const note = page.getByRole('textbox', { name: /test for equality/i })
  const attempt = 'Can I cancel just the first projection?'
  await note.fill(attempt)
  await key(page, /^Hint 1 · Equality/)
  assert.doesNotMatch(await read(page), /p₁ ∘ u and b|jointly monic/)
  await key(page, /^Hint 2 · Equality/)
  await key(page, /^Read the argument for 47/)
  const solution = await read(page)
  assert.match(solution, /jointly monic/)
  assert.match(solution, /North and East/)
  assert.match(solution, /North and West/)
  assert.doesNotMatch(solution, /q₁ ∘ f = p₂/)
  await back(page, /return to my test/i, note, attempt)
})

test('enter at 48 with no previous solution, paste both ways and compare the earlier route', async t => {
  const page = await open(t, 'swap')
  const note = page.getByRole('textbox', { name: /my two adapters/i })
  const attempt = 'Can I write f ∘ f?'
  await note.fill(attempt)
  await page.getByRole('link', { name: /review the product rule/i }).last().press('Enter')
  assert.match(page.url(), /#rules$/)
  await page.getByRole('link', { name: /48 · Two adapters/ }).press('Enter')
  await key(page, /^Hint 1 · Adapters/)
  assert.doesNotMatch(await read(page), /q₁ ∘ f = p₂|p₁ ∘ g = q₂/)
  await key(page, /^Hint 2 · Adapters/)
  await key(page, /^Read the argument for 48/)
  const solution = await read(page)
  for (const equation of ['q₁ ∘ f = p₂', 'q₂ ∘ f = p₁', 'p₁ ∘ g = q₂', 'p₂ ∘ g = q₁',
    'p₁ ∘ (g ∘ f)', 'p₂ ∘ (g ∘ f)', 'q₁ ∘ (f ∘ g)', 'q₂ ∘ (f ∘ g)']) {
    assert.ok(solution.includes(equation), equation)
  }
  await page.getByRole('img', { name: /P.*Q.*P.*X.*Y/ }).waitFor()
  assert.doesNotMatch(solution, /North and East|Theorem 39/)
  await key(page, /^Compare with 40/)
  assert.match(await read(page), /p₂, p₁[\s\S]*Theorem 39/)
  await back(page, /return to my adapters/i, note, attempt)
})

test('enter at rehearsal and catch a wire that ends at a different type', async t => {
  const page = await open(t, 'cues')
  const note = page.getByRole('textbox', { name: /rehearsal/i })
  const attempt = 'd ∘ F = a'
  await note.fill(attempt)
  assert.match(await read(page), /off, on[\s\S]*ℕ[\s\S]*c ∘ F = a/)
  await key(page, /^Hint 1 · Rehearsal/)
  assert.doesNotMatch(await read(page), /c ∘ F = b/)
  await key(page, /^Hint 2 · Rehearsal/)
  await key(page, /^Check the rehearsal/)
  const solution = await read(page)
  assert.match(solution, /c ∘ F = b[\s\S]*d ∘ F = a/)
  assert.match(solution, /\(on, 7\) → \(7, on\) → \(on, 7\)/)
  assert.match(solution, /\(n, l\) → \(l, n\) → \(n, l\)/)
  assert.doesNotMatch(solution, /North and East|jointly monic/)
  await back(page, /return to my rehearsal/i, note, attempt)
})

test('enter at the dial, visit the old cue by keyboard and recover the unfinished comparison', async t => {
  const page = await open(t, 'dial', true)
  const note = page.getByRole('textbox', { name: /dial/i })
  const attempt = 'Do the two right-only requests mean the same thing?'
  await note.fill(attempt)
  const popup = page.waitForEvent('popup')
  await page.getByRole('link', { name: /original cue/i }).press('Enter')
  const old = await popup
  await old.waitForLoadState()
  assert.match(old.url(), /pair-codes.html#prediction$/)
  assert.equal(await old.evaluate(() => window.opener), null)
  await old.close()
  assert.equal(await note.inputValue(), attempt)
  await key(page, /^Hint 1 · Dial/)
  assert.doesNotMatch(await read(page), /turn\(y, x\)/)
  await key(page, /^Hint 2 · Dial/)
  await key(page, /^Compare the dial/)
  assert.match(await read(page), /turn\(x, y\)[\s\S]*turn\(y, x\)[\s\S]*East[\s\S]*West/)
  await back(page, /return to my dial/i, note, attempt)
})
