const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function visit(t, anchor, javaScriptEnabled) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 720 } })
  await page.context().setOffline(true)
  page.setDefaultTimeout(2500)
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  await page.goto(pathToFileURL('library/study/carry.html').href + '#' + anchor)
  assert.equal(await page.evaluate(() => matchMedia('(scripting: enabled)').matches), javaScriptEnabled)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const fits = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)
const resume = async (page, name, field, value) => {
  await page.getByRole('link', { name }).press('Enter')
  assert.ok(await field.evaluate(node => document.activeElement === node))
  assert.equal(await field.inputValue(), value)
}

for (const scripts of [true, false]) {
  test('try both switches and exhaust the other lifts, scripting ' + scripts, async t => {
    const page = await visit(t, 'switch', scripts)
    const field = page.getByRole('textbox', { name: /my switches/i })
    const note = 'Take the other odd step.'
    await field.fill(note)
    const challenge = await read(page)
    assert.match(challenge, /π\(a, x\) = x/)
    assert.match(challenge, /central series/i)
    assert.match(challenge, /factor set/i)
    const answers = /3 \+ 3 = 2|class one|\(1, 1\) \+ \(1, 1\)/
    assert.doesNotMatch(challenge, answers)
    for (const hint of [/^Switch hint 1/, /^Switch hint 2/]) {
      await reveal(page, hint)
      assert.doesNotMatch(await read(page), answers)
    }
    if (scripts) assert.equal(await page.evaluate(() => window.find('3 + 3 = 2')), false)
    await reveal(page, /^Compare the switches/)
    const worked = await read(page)
    assert.match(worked, /class one/i)
    assert.match(worked, /3 \+ 3 = 2/)
    assert.match(worked, /\(1, 1\) \+ \(1, 1\)/)
    assert.match(worked, /f\(1, 1\) = 1/)
    assert.match(worked, /isomorphism/i)
    await resume(page, /resume my switches/i, field, note)
    assert.ok(await fits(page))
  })
}

for (const scripts of [true, false]) {
  test('enter at ten positions, attempt a repair and return, scripting ' + scripts, async t => {
    const page = await visit(t, 'ten', scripts)
    const field = page.getByRole('textbox', { name: /my repair/i })
    const note = 'I get 6. Which units?'
    await field.fill(note)
    const task = await read(page)
    assert.match(task, /s\(1\) = 3/)
    assert.match(task, /C₅/)
    for (const hint of [/^Dial hint 1/, /^Dial hint 2/]) {
      await reveal(page, hint)
      assert.doesNotMatch(await read(page), /3 \+ 3 = 6|t\(1\) = 5|class one/)
    }
    await reveal(page, /^Check my repair/)
    const worked = await read(page)
    assert.match(worked, /3 \+ 3 = 6/)
    assert.match(worked, /t\(1\) = 5/)
    assert.match(worked, /3, 0, 2, 4, 1/)
    await resume(page, /resume my repair/i, field, note)
    assert.ok(await fits(page))
  })
}

test('skip known definitions and recover the same change law without either solution', async t => {
  const page = await visit(t, 'switch', true)
  await page.getByRole('radio', { name: /know extensions/i }).press('Space')
  assert.doesNotMatch(await read(page), /Assume the ideas/)
  assert.match(await read(page), /K = ker π/)
  await page.getByRole('link', {name: /compare adjustments/i}).press('Enter')
  await reveal(page, /^Read the change/)
  const text = await read(page)
  assert.match(text, /c\(x\) \+ c\(y\) − c\(x \+ y\)/)
  assert.match(text, /1 \+ 1 = 0/)
  assert.doesNotMatch(text, /3, 0, 2, 4, 1|3 \+ 3 = 2/)
  assert.ok(await fits(page))
})

for (const scripts of [true, false]) {
  test('visit the general argument and inherited proof from the repair, scripting ' + scripts, async t => {
    const page = await visit(t, 'ten', scripts)
    const field = page.getByRole('textbox', { name: /my repair/i })
    const note = 'I used the opposite correction.'
    await field.fill(note)
    await reveal(page, /^Check my repair/)
    await reveal(page, /^Read the change/)
    for (const [label, expected] of [
      [/general argument/i, /arbitrary extension/i],
      [/inherited proof/i, /associativity is the cocycle identity/i],
    ]) {
      const target = page.getByRole('link', {name: label})
      assert.equal(await target.getAttribute('target'), '_blank')
      assert.equal(await target.getAttribute('rel'), 'noopener')
      const popup = page.waitForEvent('popup', { timeout: 3000 })
      await target.press('Enter')
      const guest = await popup
      await guest.waitForLoadState('load', { timeout: 3000 })
      assert.match(await guest.locator('body').innerText(), expected)
      if (new URL(guest.url()).hash === '#argument') {
        await reveal(guest, /^Read the argument/)
        assert.match(await read(guest), /c\(x\) \+ x · c\(y\) − c\(xy\)/)
      } else {
        assert.match(await read(guest), /i\(−c\(xy\)\)/)
      }
      assert.ok(await fits(guest))
      await guest.close()
      await resume(page, /resume my repair/i, field, note)
      assert.match(await read(page), /3, 0, 2, 4, 1/)
    }
  })
}

for (const scripts of [true, false]) {
  test('inspect the Lean witness by keyboard without losing either attempt, scripting ' + scripts, async t => {
    const page = await visit(t, 'switch', scripts)
    const first = page.getByRole('textbox', { name: /my switches/i })
    const second = page.getByRole('textbox', { name: /my repair/i })
    await first.fill('Does a section preserve zero?')
    await second.fill('Check all five.')
    await reveal(page, /^Inspect the evidence/)
    const link = page.getByRole('link', {name: /Lean certificate/i})
    assert.equal(await link.getAttribute('target'), '_blank')
    assert.equal(await link.getAttribute('rel'), 'noopener')
    const popup = page.waitForEvent('popup', { timeout: 3000 })
    await link.press('Enter')
    const guest = await popup
    await guest.waitForLoadState('load', { timeout: 3000 })
    const text = await guest.locator('body').innerText()
    for (const name of ['obstruction', 'repair', 'returnToDials']) assert.ok(text.includes('theorem ' + name))
    await guest.close()
    await resume(page, /back to my switches/i, first, 'Does a section preserve zero?')
    await resume(page, /back to my repair/i, second, 'Check all five.')
    assert.ok(await fits(page))
  })
}
