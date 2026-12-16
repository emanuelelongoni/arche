const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, fragment = '', javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({
    javaScriptEnabled, offline: true, viewport: { width: 320, height: 720 },
  })
  context.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  const page = await context.newPage()
  page.setDefaultTimeout(2500)
  await page.goto(pathToFileURL('library/study/balance.html').href + fragment)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const link = (page, name) => page.getByRole('link', { name }).press('Enter')
const focused = field => field.evaluate(node => node === document.activeElement)
const fits = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)

test('try the full balance challenge before finding a surviving class or changing the arrow', async t => {
  const page = await open(t)
  const task = await read(page)
  assert.match(task, /\(2n, 2n\)/)
  assert.match(task, /x − y/)
  assert.match(task, /\(2n, n\)/)
  assert.doesNotMatch(task, /parity|ℤ\/2ℤ/)
  const field = page.getByRole('textbox', { name: /my prediction/i })
  await field.fill('If the difference is zero, can I clear both?')
  assert.equal(await page.evaluate(() => window.find('ℤ/2ℤ')), false)
  await reveal(page, /^First hint.*counters/i)
  assert.doesNotMatch(await read(page), /parity|ℤ\/2ℤ/)
  await reveal(page, /^Second hint.*counters/i)
  assert.doesNotMatch(await read(page), /ℤ\/2ℤ/)
  await reveal(page, /^Compare.*counters/i)
  const worked = await read(page)
  for (const step of [/g ∘ f = 0/, /im f ⊆ ker g/, /ker g \/ im f/, /\(1, 1\)/,
    /ℤ\/2ℤ/, /\(2, 1\)/, /exact sequence/i]) assert.match(worked, step)
  await link(page, /return to my prediction/i)
  assert.ok(await focused(field))
  assert.equal(await field.inputValue(), 'If the difference is zero, can I clear both?')
  assert.ok(await fits(page))
})

for (const scripts of [true, false]) {
  for (const [entry, first, second] of [['counters', 'f', 'g'], ['transfer', 'p', 'q']]) {
    test(entry + ' entry offers both tests and the quotient in either reading mode, scripts ' + scripts, async t => {
      const transfer = entry === 'transfer'
      const page = await open(t, transfer ? '#transfer' : '', scripts)
      const reminder = page.getByRole('note', { name: new RegExp(entry, 'i') })
      const field = page.getByRole('textbox', { name: transfer ? /my transfer/i : /my prediction/i })
      await field.fill('What can I divide by?')
      for (const familiar of [false, true]) {
        if (familiar) {
          if (transfer) await link(page, /review the terms/i)
          await page.getByRole('radio', { name: /I know/i }).press('Space')
          if (transfer) await link(page, /resume my transfer/i)
        }
        const text = await reminder.innerText()
        assert.match(text, /complex.*zero.*every integer n/i)
        assert.ok(text.includes(second + '(' + first + '(n))'))
        assert.match(text, /exact.*equal/i)
        assert.ok(text.includes('im ' + first + ' ⊆ ker ' + second))
        assert.match(text, /if .*homology/i)
        assert.ok(text.includes('ker ' + second + ' / im ' + first))
        assert.doesNotMatch(await read(page), /parity|ℤ\/2ℤ|only the zero class|im p = ker q|2n = 1/)
        assert.equal(await field.inputValue(), 'What can I divide by?')
        assert.ok(await fits(page))
      }
    })
  }

  test('enter via a transfer, solve and return without uncovering the counters, scripts ' + scripts, async t => {
    const page = await open(t, '#transfer', scripts)
    const field = page.getByRole('textbox', { name: /my transfer/i })
    await field.fill('Try taking n to be the first entry.')
    const task = page.getByRole('region', { name: /transfer/i })
    assert.match(await task.innerText(), /x \+ y/)
    await reveal(page, /^First hint.*transfer/i)
    await reveal(page, /^Second hint.*transfer/i)
    assert.doesNotMatch(await task.innerText(), /im p = ker q/)
    await reveal(page, /^Check.*transfer/i)
    const answer = await task.innerText()
    assert.match(answer, /\(x, −x\)/)
    assert.match(answer, /im p = ker q/)
    assert.match(answer, /only.*zero class/i)
    await link(page, /back to the counters/i)
    assert.ok(await focused(page.getByRole('textbox', { name: /my prediction/i })))
    assert.doesNotMatch(await read(page), /ℤ\/2ℤ/)
    await link(page, /resume my transfer/i)
    assert.ok(await focused(field))
    assert.equal(await field.inputValue(), 'Try taking n to be the first entry.')
    assert.ok(await fits(page))
  })

  test('skip reminders, visit a quotient of sets and keep the open question, scripts ' + scripts, async t => {
    const page = await open(t, '', scripts)
    const field = page.getByRole('textbox', { name: /my prediction/i })
    await field.fill('Can one label serve both counters?')
    assert.match(await read(page), /kernel reminder/i)
    await page.getByRole('radio', { name: /I know/i }).press('Space')
    assert.doesNotMatch(await read(page), /kernel reminder/i)
    const opening = page.waitForEvent('popup')
    await link(page, /visit.*tickets/i)
    const other = await opening
    await other.getByRole('heading', { name: /stamp.*ticket/i }).waitFor()
    await other.close()
    await link(page, /resume my prediction/i)
    assert.ok(await focused(field))
    assert.equal(await field.inputValue(), 'Can one label serve both counters?')
    assert.doesNotMatch(await read(page), /ℤ\/2ℤ/)
    assert.ok(await fits(page))
  })
}

test('inspect the proofs, failed tests and source offline while keeping the solution closed', async t => {
  const page = await open(t)
  await reveal(page, /^Inspect.*evidence/i)
  assert.match(await read(page), /Arche\.Balance\.counters/)
  assert.ok(await fits(page))
  for (const [name, pattern] of [
    ['Source map', /A\.p198-201\.homology/],
    ['Composite proof', /Arche\.Balance\.test/],
    ['Vanishing proof', /Arche\.Balance\.vanishing/],
    ['Counter solution', /Arche\.Balance\.counters/],
    ['Transfer solution', /Arche\.Balance\.transfer/],
    ['Missed pair', /Arche\.Balance\.missed/],
    ['Changed arrow', /Arche\.Balance\.changed/],
    ['Lean source', /theorem parity/],
    ['Public import', /#print axioms Arche.Balance.counters/],
    ['Proof guide', /M050\/A.p194-197/],
  ]) {
    const arrival = Promise.race([
      page.waitForEvent('popup').then(tab => ({ tab })),
      page.waitForEvent('download').then(download => ({ download }))
    ])
    await link(page, new RegExp('^' + name + '$', 'i'))
    const { tab, download } = await arrival
    if (tab) {
      assert.match(await tab.locator('body').innerText(), pattern)
      await tab.close()
    } else {
      let text = ''
      for await (const chunk of await download.createReadStream()) text += chunk
      assert.match(text, pattern)
    }
  }
  assert.doesNotMatch(await read(page), /ℤ\/2ℤ/)
})
