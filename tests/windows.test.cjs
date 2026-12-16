const {test} = require('node:test')
const assert = require('node:assert/strict')
const {pathToFileURL} = require('node:url')
const {chromium} = require('playwright')

async function open(t, entry = '', javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({javaScriptEnabled, offline: true,
    viewport: {width: 320, height: 730}})
  context.setDefaultTimeout(3000)
  context.on('request', req => assert.equal(new URL(req.url()).protocol, 'file:'))
  const page = await context.newPage()
  await page.goto(pathToFileURL('library/study/windows.html').href + entry)
  return page
}
const show = (region, name) => region.getByText(name).press('Enter')
const follow = (region, name) => region.getByRole('link', {name}).press('Enter')
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('test every open before learning which point to fix', async t => {
  const p = await open(t)
  await follow(p, /try the window/i)
  const task = p.getByRole('region', {name: /window/i})
  assert.match(await task.innerText(), /connected neighbourhood.*every open.*component.*relative/is)
  assert.equal(await p.evaluate(() => window.find('maximality')), false)
  const note = task.getByRole('textbox')
  await note.fill('What happens at another point?')
  await show(task, /hint 1/i)
  assert.match(await task.innerText(), /another point/i)
  await show(task, /hint 2/i)
  assert.match(await task.innerText(), /open.*inside/is)
  assert.doesNotMatch(await task.innerText(), /maximality/i)
  await show(task, /full solution/i)
  assert.match(await task.innerText(), /maximality.*open in X.*component.*neighbourhood/is)
  await fits(p)
  await follow(task, /retry/i)
  assert.equal(await note.inputValue(), 'What happens at another point?')
})

for (const [hash, heading, prompt, second, answer] of [
  ['window', /window test/i, /connected neighbourhood.*every open.*component.*relative/is,
    /open window.*neighbourhood/is, /maximality.*open in X.*component.*neighbourhood/is],
  ['switch', /switchboard/i, /hub.*∞.*all.*topology.*connected.*component.*locally/is,
    /isolate.*complement/is, /maximum.*union.*hub.*singleton.*n.*tail.*locally connected/is],
  ['paths', /paths/i, /path.*neighbourhood.*open.*component.*connected/is,
    /other path components/i, /maximality.*intersection.*complement.*separation.*path connected/is]
]) {
  for (const scripts of [true, false]) {
    test('start directly at ' + hash + ', scripts ' + scripts, async t => {
      const p = await open(t, '#' + hash, scripts)
      await p.getByRole('radio', {name: /know open sets/i}).check()
      const task = p.getByRole('region', {name: heading})
      assert.match(await task.innerText(), prompt)
      const note = task.getByRole('textbox')
      await note.fill('Keep this alternative.')
      await show(task, /hint 2/i)
      assert.match(await task.innerText(), second)
      assert.doesNotMatch(await task.innerText(), answer)
      await show(task, /hint 1/i)
      assert.doesNotMatch(await task.innerText(), answer)
      await show(task, /full solution/i)
      assert.match(await task.innerText(), answer)
      await fits(p)
      await follow(task, /retry/i)
      assert.equal(await note.inputValue(), 'Keep this alternative.')
      await follow(task, /return to the window/i)
      assert.match(p.url(), /#window$/)
    })
  }
}

for (const scripts of [true, false]) {
  test('visit a prerequisite and the proof guide with notes intact, scripts ' + scripts, async t => {
    const p = await open(t, '#paths', scripts)
    const task = p.getByRole('region', {name: /paths/i})
    const note = task.getByRole('textbox')
    await note.fill('Does the converse hold?')
    await show(task, /hint 1/i)
    const visit = async (label, address, text) => {
      const [tab] = await Promise.all([p.waitForEvent('popup'), follow(p, label)])
      await tab.waitForLoadState()
      assert.match(tab.url(), address)
      assert.equal(await tab.evaluate(() => window.opener), null)
      assert.match(await tab.locator('body').innerText(), text)
      await tab.close()
      assert.equal(await note.inputValue(), 'Does the converse hold?')
      assert.match(await task.innerText(), /shrinking/i)
      assert.doesNotMatch(await task.innerText(), /maximality/i)
    }
    await visit(/revisit the path argument/i, /sine-curve\.html#journey$/, /path connected/i)
    await show(p, /^Sources and evidence/)
    await visit(/proof guide/i, /windows\.md$/, /M070\.q08/)
    const {readFile} = require('node:fs/promises')
    for (const [name, expected] of [
      ['source map', /B\.p043-046/], ['Window criterion', /proves: top\.windows\.criterion/],
      ['Hub witness', /refutes: top\.windows\.global/], ['Paths solution', /solves: x\.top\.windows\.paths/],
      ['Lean source', /theorem agree/], ['Import test', /import Arche/]
    ]) {
      const link = p.getByRole('link', {name, exact: true})
      assert.equal(await link.getAttribute('target'), '_blank')
      assert.equal(await link.getAttribute('rel'), 'noopener')
      const url = new URL(await link.getAttribute('href'), p.url()).href
      const {promise, resolve} = Promise.withResolvers()
      const tab = popup => resolve({popup})
      const file = download => resolve({download})
      p.once('popup', tab)
      p.once('download', file)
      const timer = setTimeout(() => resolve({}), 4000)
      await link.press('Enter')
      const {popup, download} = await promise
      clearTimeout(timer)
      p.off('popup', tab)
      p.off('download', file)
      assert.ok(popup || download, 'Could not open ' + name)
      if (popup) {
        await popup.waitForLoadState()
        assert.equal(popup.url(), url)
        assert.equal(await popup.evaluate(() => window.opener), null)
        assert.match(await popup.locator('body').innerText(), expected)
        await popup.close()
      } else {
        assert.equal(download.url(), url)
        assert.match(await readFile(await download.path(), 'utf8'), expected)
      }
      assert.equal(await note.inputValue(), 'Does the converse hold?')
      assert.match(await task.innerText(), /shrinking/i)
      assert.doesNotMatch(await task.innerText(), /maximality/i)
      assert.ok(await link.evaluate(a => a === document.activeElement))
    }
    await follow(p, /resume the paths/i)
    assert.equal(await note.evaluate(field => field === document.activeElement), true)
    await fits(p)
  })
}

for (const scripts of [true, false]) {
  test('compare two lamp questions and return to the missing open, scripts ' + scripts, async t => {
    const p = await open(t, '#switch', scripts)
    const task = p.getByRole('region', {name: /switchboard/i})
    const note = task.getByRole('textbox')
    await note.fill('Keep the points other than the hub.')
    await show(task, /full solution/i)
    const [tab] = await Promise.all([p.waitForEvent('popup'), follow(task, /category theory/i)])
    await tab.waitForLoadState()
    assert.match(tab.url(), /product-test\.html$/)
    assert.equal(await tab.evaluate(() => window.opener), null)
    assert.match(await tab.locator('body').innerText(), /one code for each pair/i)
    await tab.close()
    assert.equal(await note.inputValue(), 'Keep the points other than the hub.')
    assert.match(await task.innerText(), /window.*testing X alone/is)
    await follow(task, /return to the window/i)
    assert.match(p.url(), /#window$/)
  })
}

test('the path question supplies both local definitions before revealing a hint', async t => {
  const p = await open(t, '#paths')
  const task = p.getByRole('region', {name: /paths/i})
  assert.match(await task.innerText(), /local connectedness.*connected neighbourhood/i)
})
