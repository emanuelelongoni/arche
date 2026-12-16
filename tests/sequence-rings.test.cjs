const assert = require('node:assert/strict')
const { readFile } = require('node:fs/promises')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, fragment, javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ offline: true, javaScriptEnabled, viewport: { width: 320, height: 720 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(2500)
  await page.goto(pathToFileURL('library/study/sequence-rings.html').href + fragment)
  return page
}
const reveal = (region, name) => region.getByText(name).press('Enter')
const link = (region, name) => region.getByRole('link', { name }).press('Enter')
const fits = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)
const focused = field => field.evaluate(node => node === document.activeElement)

test('attempt all of Roman III 1.8 before asking for a single hint', async t => {
  const page = await open(t, '#book')
  const book = page.getByRole('region', { name: /sequences/i })
  for (const clue of [/ℝ/, /ℂ/, /finite support/, /converge to zero/, /bounded/, /vector space/,
    /ambient/, /own identity/, /without requiring/]) assert.match(await book.innerText(), clue)
  const notes = book.getByRole('textbox')
  await notes.fill('I ruled out one candidate. Could another work?')
  assert.equal(await page.evaluate(() => window.find('pulse')), false)
  await reveal(book, /^First hint/)
  assert.match(await book.innerText(), /scalar/)
  assert.equal(await page.evaluate(() => window.find('pulse')), false)
  await reveal(book, /^Second hint/)
  assert.match(await book.innerText(), /pulse/)
  assert.equal(await page.evaluate(() => window.find('all three pass')), false)
  await reveal(book, /^Third hint/)
  assert.match(await book.innerText(), /ε\/\(\|a\| \+ 1\)/)
  assert.equal(await page.evaluate(() => window.find('all three pass')), false)
  const popup = page.waitForEvent('popup')
  await link(book, /tracks/)
  const tracks = await popup
  await tracks.getByText(/rational/i).first().waitFor()
  await tracks.close()
  await link(book, /resume my sequence/i)
  assert.ok(await focused(notes))
  assert.match(await notes.inputValue(), /Could another work/)
  assert.ok(await fits(page))
})

for (const scripts of [true, false]) {
  test('check both scalars, the product estimates and an arbitrary identity, scripts ' + scripts, async t => {
    const page = await open(t, '', scripts)
    const book = page.getByRole('region', { name: /sequences/i })
    await book.getByRole('radio', { name: /I know/ }).press('Space')
    assert.doesNotMatch(await book.innerText(), /N may depend/)
    assert.doesNotMatch(await book.innerText(), /ε\/2|MN|eᵢ = 1/)
    await reveal(book, /^Check the three/)
    const answer = await book.innerText()
    for (const result of [/−1/, /finite union/, /ε\/2/, /ε\/\(\|a\| \+ 1\)/, /MN/,
      /eᵢ = 1/, /ε = 1/, /all three pass/i, /blue 8/i]) assert.match(answer, result)
    assert.ok(await fits(page))
  })
}

for (const scripts of [true, false]) {
  test('enter at pairs, test a failed product and return to the ambiguity, scripts ' + scripts, async t => {
    const page = await open(t, '#pairs', scripts)
    const pairs = page.getByRole('region', { name: /pairs/i })
    const task = await pairs.innerText()
    for (const clue of [/ℝ/, /ℂ/, /coordinate/, /\(t, 0\)/, /\(t, −t\)/, /ambient/, /identity/]) {
      assert.match(task, clue)
    }
    const notes = pairs.getByRole('textbox')
    await notes.fill('Which dial is never used?')
    await reveal(pairs, /^First hint/)
    assert.doesNotMatch(await pairs.innerText(), /\(1, 0\)/)
    await reveal(pairs, /^Second hint/)
    assert.doesNotMatch(await pairs.innerText(), /1 ≠ −1/)
    await reveal(pairs, /^Check the pairs/)
    const answer = await pairs.innerText()
    for (const result of [/\(1, 0\)/, /1 ≠ −1/, /second coordinate/]) assert.match(answer, result)
    await link(pairs, /return to the sequence/i)
    assert.ok(await focused(page.getByRole('textbox', { name: /sequence/i })))
    await link(page, /resume the pairs/i)
    assert.ok(await focused(notes))
    assert.equal(await notes.inputValue(), 'Which dial is never used?')
    assert.ok(await fits(page))
  })
}

test('inspect the exact product failure in the draft and the proof log', async t => {
  const page = await open(t, '#pairs', false)
  const notes = page.getByRole('textbox', { name: /checks for A/i })
  await notes.fill('I was multiplying by a scalar.')
  await reveal(page, /^Inspect the arguments/)
  for (const [label, expected] of [['Product witness', /Arche\.SequenceRings\.productCounter/],
    ['Proof guide', /R\.x1\.8\/subrings\/direct/], ['Lean source', /theorem sparseIdentity/]]) {
    const opened = Promise.race([
      page.waitForEvent('download').then(file => ({ file })),
      page.waitForEvent('popup').then(tab => ({ tab })),
    ])
    await link(page, label)
    const { file, tab } = await opened
    if (tab) {
      await tab.waitForLoadState()
      assert.match(await tab.locator('body').innerText(), expected)
      await tab.close()
    } else {
      assert.match(await readFile(await file.path(), 'utf8'), expected)
    }
    assert.equal(await notes.inputValue(), 'I was multiplying by a scalar.')
  }
})
