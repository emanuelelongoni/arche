const { test } = require('node:test')
const assert = require('node:assert/strict')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, entry = '', javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({ javaScriptEnabled, offline: true,
    viewport: { width: 320, height: 740 } })
  context.setDefaultTimeout(3000)
  context.on('request', req => assert.equal(new URL(req.url()).protocol, 'file:'))
  const page = await context.newPage()
  await page.goto(pathToFileURL('library/study/baire.html').href + entry)
  return page
}
const show = (region, name) => region.getByText(name).press('Enter')
const follow = (region, name) => region.getByRole('link', {name}).press('Enter')
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('try the entire book challenge before seeing a method', async t => {
  const p = await open(t)
  await follow(p, /exercise 3\.10/i)
  const task = p.getByRole('region', {name: /exercise 3\.10/i})
  assert.match(await task.innerText(), /complete metric.*countable.*open.*dense.*intersection.*dense/is)
  assert.equal(await p.evaluate(() => window.find('nested balls')), false)
  const note = task.getByRole('textbox')
  await note.fill('Meet each requirement in turn. Who survives?')
  await show(task, /hint 1/i)
  assert.match(await task.innerText(), /nonempty open W/i)
  assert.doesNotMatch(await task.innerText(), /closure|Cauchy tail/)
  await show(task, /hint 2/i)
  assert.match(await task.innerText(), /closure/)
  assert.doesNotMatch(await task.innerText(), /δ\/2/)
  await show(task, /full solution/i)
  assert.match(await task.innerText(), /W ∩ G₀.*δ\/2.*1\/\(n.*closure.*Cauchy.*complete.*W.*empty/is)
  await fits(p)
  await follow(task, /retry/i)
  assert.equal(await note.inputValue(), 'Meet each requirement in turn. Who survives?')
})

for (const [hash, heading, prompt, answer] of [
  ['book', /exercise 3\.10/i, /complete metric.*countable.*dense.*Cauchy/is,
    /W ∩ G₀.*closure.*Cauchy.*complete.*empty intersection/is],
  ['rational', /rational/i, /ℚ.*open.*dense.*intersection.*Cauchy/is,
    /singleton.*between.*empty.*Cauchy.*limit.*complete/is],
  ['strip', /strip/i, /a < b.*real.*list.*avoid/is,
    /singleton.*between.*complete.*interval.*every/is]
]) {
  for (const scripts of [true, false]) {
    test('enter ' + hash + ' on its own, scripts ' + scripts, async t => {
      const p = await open(t, '#' + hash, scripts)
      await p.getByRole('radio', {name: /know metric/i}).check()
      const task = p.getByRole('region', {name: heading})
      assert.match(await task.innerText(), prompt)
      const note = task.getByRole('textbox')
      await note.fill('Keep this alternative.')
      await show(task, /hint 1/i)
      assert.doesNotMatch(await task.innerText(), answer)
      await show(task, /hint 2/i)
      assert.doesNotMatch(await task.innerText(), answer)
      await show(task, /full solution/i)
      assert.match(await task.innerText(), answer)
      await fits(p)
      await follow(task, /retry/i)
      assert.equal(await note.inputValue(), 'Keep this alternative.')
      await follow(task, /return to exercise/i)
      assert.match(p.url(), /#book$/)
    })
  }
}

for (const scripts of [true, false]) {
  test('leave for sets and inspect the proof without losing a first hint, scripts ' + scripts, async t => {
    const p = await open(t, '#rational', scripts)
    const task = p.getByRole('region', {name: /rational/i})
    const note = task.getByRole('textbox')
    await note.fill('Does the order of the list matter?')
    await show(task, /hint 1/i)
    const visit = async (label, address, text) => {
      const [tab] = await Promise.all([p.waitForEvent('popup'), follow(p, label)])
      await tab.waitForLoadState()
      assert.match(tab.url(), address)
      assert.equal(await tab.evaluate(() => window.opener), null)
      assert.match(await tab.locator('body').innerText(), text)
      await tab.close()
      assert.equal(await note.inputValue(), 'Does the order of the list matter?')
      assert.match(await task.innerText(), /to the right/i)
      assert.doesNotMatch(await task.innerText(), /intersection is empty/i)
    }
    await visit(/surjections in sets/i, /cancellation\.html#sets$/, /surjective/)
    await show(p, /^Sources and evidence/)
    await visit(/proof guide/i, /baire\.md$/, /M069\.q08/)
    const { readFile } = await import('node:fs/promises')
    for (const [name, expected] of [
      ['Source map', /B\.x3\.10/], ['Nested balls', /proves: top\.baire\.nested/],
      ['Rational witness', /refutes: top\.baire\.lost/], ['Strip solution', /solves: x\.top\.baire\.strip/],
      ['Lean source', /theorem noLimit/], ['Import test', /import Arche/]
    ]) {
      const link = p.getByRole('link', {name, exact: true})
      assert.equal(await link.getAttribute('target'), '_blank')
      assert.equal(await link.getAttribute('rel'), 'noopener')
      const url = new URL(await link.getAttribute('href'), p.url())
      assert.match(await readFile(url, 'utf8'), expected)
    }
    await follow(p, /resume the rational/i)
    assert.equal(await note.evaluate(field => field === document.activeElement), true)
    await fits(p)
  })
}

for (const [hash, heading] of [['book', /exercise 3\.10/i], ['rational', /rational/i]]) {
  for (const scripts of [true, false]) {
    test('open only the second hint at ' + hash + ', scripts ' + scripts, async t => {
      const p = await open(t, '#' + hash, scripts)
      const task = p.getByRole('region', {name: heading})
      await show(task, /hint 2/i)
      const help = await task.innerText()
      assert.match(help, /closed.*complement.*open.*closure.*smallest closed/is)
      assert.doesNotMatch(help, /δ\/2|intersection is empty/i)
      await fits(p)
    })
  }
}
