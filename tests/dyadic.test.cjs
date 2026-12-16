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
  await page.goto(pathToFileURL('library/study/dyadic.html').href + entry)
  return page
}
const show = (region, name) => region.getByText(name).press('Enter')
const follow = (region, name) => region.getByRole('link', {name}).press('Enter')
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('make a continuous reading between two closed regions', async t => {
  const p = await open(t)
  await follow(p, /build a dial/i)
  const task = p.getByRole('region', {name: /two regions/i})
  assert.match(await task.innerText(), /normal.*closed.*continuous.*dyadic.*rays/is)
  assert.equal(await p.evaluate(() => window.find('lower bound')), false)
  const note = task.getByRole('textbox')
  await note.fill('Leave room at the edge.')
  await show(task, /hint 1/i)
  assert.match(await task.innerText(), /closure/i)
  assert.doesNotMatch(await task.innerText(), /infimum/i)
  await show(task, /hint 2/i)
  assert.match(await task.innerText(), /infimum/i)
  assert.doesNotMatch(await task.innerText(), /lower bound/i)
  await show(task, /full solution/i)
  assert.match(await task.innerText(), /shrink.*even.*odd.*floor.*lower bound.*f\(x\) = 0.*f\(x\) = 1.*f < t.*f > t.*continuous/is)
  await fits(p)
  await follow(task, /retry/i)
  assert.equal(await note.inputValue(), 'Leave room at the edge.')
})

for (const [hash, heading, prompt, second, answer] of [
  ['dial', /two regions/i, /normal.*closed.*continuous.*dyadic.*rays/is,
    /infimum/i, /shrink.*even.*odd.*floor.*lower bound.*f\(x\) = 0.*f\(x\) = 1.*f < t.*f > t.*continuous/is],
  ['line', /real line/i, /x ≤ −1.*x ≥ 1.*x < r.*inf.*continuous/is,
    /between/i, /closed.*cl.*x ≤ 0.*0 < x < 1.*x ≥ 1.*continuous/is],
  ['reverse', /backwards/i, /x ≤ −1.*x ≥ 1.*cl.*inf.*one/is,
    /2 − r/i, /closed.*r < s.*2 − s.*x = 1.*zero.*one/is]
]) {
  for (const scripts of [true, false]) {
    test('start directly at ' + hash + ', scripts ' + scripts, async t => {
      const p = await open(t, '#' + hash, scripts)
      assert.ok(await p.evaluate(() => !!document.querySelector(':target')))
      const task = p.getByRole('region', {name: heading})
      assert.match(await task.innerText(), prompt)
      if (hash === 'reverse') {
        // The challenge itself asks for a possible wrong reading. Only the
        // help labels must be neutral about which outcome actually occurs.
        const labels = await task.getByText(/^(hint [12]|full solution)/i).allInnerTexts()
        assert.equal(labels.length, 3)
        assert.doesNotMatch(labels.join(' '), /wrong|false|fail|counterexample|refut|zero/i)
        assert.doesNotMatch(await task.innerText(), /2 − r|x = 1/i)
      }
      await p.getByRole('radio', {name: /know open sets/i}).check()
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
      await follow(task, /return to the dial/i)
      assert.match(p.url(), /#dial$/)
    })
  }
}

for (const scripts of [true, false]) {
  test('inspect evidence and resume an unfinished proof, scripts ' + scripts, async t => {
    const p = await open(t, '#dial', scripts)
    const task = p.getByRole('region', {name: /two regions/i})
    const note = task.getByRole('textbox')
    await note.fill('Keep the second open.')
    await show(task, /hint 1/i)
    const {readFile} = require('node:fs/promises')
    const visit = async (name, expected) => {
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
      assert.equal(await note.inputValue(), 'Keep the second open.')
      assert.match(await task.innerText(), /closure/i)
      assert.doesNotMatch(await task.innerText(), /infimum/i)
      assert.ok(await link.evaluate(a => a === document.activeElement))
    }
    await visit('Shrinking a closed region', /protect a closed region/i)
    await visit('Compare Baire’s construction', /complete metric space/i)
    await visit('The porter’s keys', /receipt lists/i)
    await show(p, /^Sources and evidence/)
    await visit('Proof guide', /M071\.q07/)
    await visit('Dyadic recursion', /proves: top\.dyadic\.build/)
    await visit('High readings', /proves: top\.dyadic\.high/)
    await visit('Line solution', /solves: x\.top\.dyadic\.line/)
    await visit('Reversed family', /refutes: top\.dyadic\.reverse/)
    await visit('Lean source', /theorem separate/)
    await visit('Import test', /import Arche/)
    await follow(p, /resume the dial/i)
    assert.equal(await note.evaluate(field => field === document.activeElement), true)
    await fits(p)
  })
}
