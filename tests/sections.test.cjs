const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function enter(t, fragment, javaScriptEnabled) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 720 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(3000)
  await page.context().setOffline(true)
  await page.goto(pathToFileURL('library/study/sections.html').href + fragment)
  assert.equal(await page.evaluate(() => matchMedia('(scripting: enabled)').matches), javaScriptEnabled)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const link = (page, name) => page.getByRole('link', { name }).press('Enter')
const fits = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)
const focused = field => field.evaluate(node => node === document.activeElement)

for (const scripts of [true, false]) {
  test('try the lifts before asking whether the extension splits, scripts ' + scripts, async t => {
    const page = await enter(t, '#lifts', scripts)
    const note = page.getByRole('textbox', { name: /my lifts/i })
    await note.fill('Does one miss rule out splitting?')
    assert.match(await read(page), /1, 2, 4/)
    for (const hint of [/^Lift hint 1/, /^Lift hint 2/]) {
      await reveal(page, hint)
      assert.doesNotMatch(await read(page), /3, 1, 4, 6/)
    }
    if (scripts) assert.equal(await page.evaluate(() => window.find('3, 1, 4, 6')), false)
    await reveal(page, /^Compare the lifts/)
    const text = await read(page)
    assert.match(text, /3, 1, 4, 6/)
    assert.match(text, /4, 6, 3, 1/)
    assert.match(text, /splits/i)
    await link(page, /resume my lifts/i)
    assert.ok(await focused(note))
    assert.ok(await fits(page))
  })
}

for (const scripts of [true, false]) {
  test('enter at a right correction and distinguish two wrong answers, scripts ' + scripts, async t => {
    const page = await enter(t, '#right', scripts)
    const field = page.getByRole('textbox', { name: /my correction/i })
    await field.fill('Try subtracting the change')
    await reveal(page, /^Side hint 1/)
    await reveal(page, /^Side hint 2/)
    assert.doesNotMatch(await read(page), /3, 1, 4, 6|c\(2\) = 4/)
    await reveal(page, /^Check the side/)
    const text = await read(page)
    assert.match(text, /c\(2\) = 4/)
    assert.match(text, /−4 = 3/)
    assert.match(text, /−1 = 6/)
    assert.match(text, /wrong sign.*4/i)
    await link(page, /return to the first question/i)
    assert.ok(await focused(page.getByRole('textbox', { name: /my lifts/i })))
    assert.equal(await field.inputValue(), 'Try subtracting the change')
    assert.ok(await fits(page))
  })
}

test('skip the introduction and compare the two bracketings and the sign', async t => {
  const page = await enter(t, '', true)
  await page.getByRole('radio', { name: /know sections/i }).press('Space')
  assert.doesNotMatch(await read(page), /Forget the room/)
  assert.match(await read(page), /normalised sections/)
  await link(page, /arbitrary extension/i)
  await reveal(page, /^Read the argument/)
  const text = await read(page)
  assert.match(text, /x · f\(y, z\) \+ f\(x, yz\)/)
  assert.match(text, /f\(x, y\) \+ f\(xy, z\)/)
  assert.match(text, /c\(x\) \+ x · c\(y\) − c\(xy\)/)
  assert.match(text, /all functions/)
  assert.ok(await fits(page))
})

for (const scripts of [true, false]) {
  test('leave for homology and Lean by keyboard and recover the same note, scripts ' + scripts, async t => {
    const page = await enter(t, '#right', scripts)
    const note = page.getByRole('textbox', { name: /my correction/i })
    await note.fill('Does the output lift change sign?')
    await reveal(page, /^Check the side/)
    await reveal(page, /^Inspect the evidence/)
    for (const [label, expected] of [
      [/two counters/i, /both counters/i],
      [/Lean source/i, /theorem change/]
    ]) {
      const target = page.getByRole('link', { name: label })
      assert.equal(await target.getAttribute('target'), '_blank')
      assert.equal(await target.getAttribute('rel'), 'noopener')
      const popup = page.waitForEvent('popup')
      await target.press('Enter')
      const guest = await popup
      await guest.waitForLoadState()
      assert.match(await guest.locator('body').innerText(), expected)
      await guest.close()
      await link(page, /resume my correction/i)
      assert.ok(await focused(note))
      assert.equal(await note.inputValue(), 'Does the output lift change sign?')
      assert.match(await read(page), /−4 = 3/)
    }
    assert.ok(await fits(page))
  })
}
