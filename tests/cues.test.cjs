const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, anchor = '', javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({ offline: true, javaScriptEnabled,
    viewport: { width: 320, height: 720 } })
  context.setDefaultTimeout(3000)
  context.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  const page = await context.newPage()
  await page.goto(pathToFileURL('library/study/cues.html').href + anchor)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const follow = (page, name) => page.getByRole('link', {name}).press('Enter')
const field = (page, name) => page.getByRole('textbox', {name})
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('replace the buttons, then exchange the old wires', async t => {
  const p = await open(t)
  assert.match(await read(p), /1\s+West\s+2\s+East\s+Moon\s+East\s+Sun\s+West/)
  const note = field(p, /my wiring/i)
  await note.fill('Same light, different command?')
  assert.equal(await p.evaluate(() => window.find('1 ↦ Sun')), false)
  await reveal(p, /^Wiring hint 1/)
  await reveal(p, /^Wiring hint 2/)
  assert.doesNotMatch(await read(p), /1 ↦ Sun/)
  await reveal(p, /^Check my wiring/)
  assert.match(await read(p), /1 ↦ Sun.*2 ↦ Moon.*1.*East.*West.*equivalent/s)
  await fits(p)
  await follow(p, /resume my wiring/i)
  assert.equal(await note.inputValue(), 'Same light, different command?')
  assert.ok(await note.evaluate(el => document.activeElement === el))
})

for (const scripts of [true, false]) {
  test('distinguish commuting from universal and return from the ferry, script ' + scripts, async t => {
    const p = await open(t, '#test', scripts)
    const note = field(p, /my extra point/i)
    await note.fill('Test with East')
    await reveal(p, /^Test hint 1/)
    await reveal(p, /^Test hint 2/)
    assert.doesNotMatch(await read(p), /1 ↦ Sun/)
    await reveal(p, /^Check the stamp/)
    assert.match(await read(p), /East.*West.*commut.*East.*lift/s)
    await fits(p)
    const [tab] = await Promise.all([p.waitForEvent('popup'), follow(p, /try the ferry/i)])
    await tab.waitForLoadState()
    assert.match(tab.url(), /ferry\.html#tour$/)
    await tab.close()
    await follow(p, /resume my extra point/i)
    assert.equal(await note.inputValue(), 'Test with East')
    assert.ok(await note.evaluate(el => document.activeElement === el))
  })
}

test('take the direct route from an arbitrary injection and recover both uniqueness tests', async t => {
  const page = await open(t,'#square')
  await page.getByRole('radio',{name:/know pullbacks/i}).check()
  const draft = field(page, /my square/i)
  await draft.fill('Which choice is forced?')
  assert.match(await read(page), /s.*S → X.*j.*B → Y.*f.*X → Y.*q.*S → B/s)
  await reveal(page, /^Square hint 1/)
  await reveal(page, /^Square hint 2/)
  assert.doesNotMatch(await read(page), /1 ↦ Sun/)
  await reveal(page, /^Recover the row/)
  assert.ok(await page.getByRole('img',{name:/S.*B.*X.*Y/}).isVisible())
  assert.match(await read(page), /singleton.*preimage.*s ∘ u = a.*q ∘ u = b.*unique.*χ.*yes.*image/s)
  assert.match(await read(page), /k\(h.*h\(k.*bijection/s)
  await fits(page)
  await follow(page, /resume my square/i)
  assert.ok(await draft.evaluate(el => document.activeElement === el))
})

test('recover a family, including a dark cue, then return from topology to the original question', async t => {
  const page = await open(t,'#programme',false)
  const draft = field(page, /my programme/i)
  await draft.fill('Can an empty row be missing?')
  assert.match(await read(page), /Blackout.*Dawn\s+West\s+Noon\s+West\s+Noon\s+East/s)
  await reveal(page, /^Programme hint 1/)
  await reveal(page, /^Programme hint 2/)
  assert.doesNotMatch(await read(page), /F\(Blackout\) =/)
  await reveal(page, /^Check my programme/)
  assert.match(await read(page), /F\(Dawn\) = \{West\}.*F\(Noon\) = \{West, East\}.*F\(Blackout\) = ∅/s)
  assert.match(await read(page), /F\(d\), x.*pullback.*unique.*yes, yes, no/s)
  await fits(page)
  const [tab] = await Promise.all([page.waitForEvent('popup'), follow(page, /visit the survey/i)])
  await tab.waitForLoadState()
  assert.match(tab.url(), /sierpinski\.html#file$/)
  await tab.close()
  await follow(page, /resume my programme/i)
  assert.ok(await draft.evaluate(el => document.activeElement === el))
  assert.equal(await draft.inputValue(), 'Can an empty row be missing?')
  await follow(page, /back to the buttons/i)
  assert.ok(await field(page, /my wiring/i).evaluate(el => document.activeElement === el))
})

test('inspect the exact proof and the rejected stamp without losing a note', async t => {
  const page = await open(t)
  const draft = field(page, /my extra point/i)
  await draft.fill('Can East lift?')
  assert.equal(await page.evaluate(() => window.find('Arche.Cues')), false)
  await reveal(page, /^Sources and evidence/)
  for (const [name, pattern] of [
    ['Lamp witness', /Arche\.Cues\.collapse/],
    ['Square proof', /Arche\.Cues\.square/],
    ['Smith 95', /Definition 95/],
    ['Smith 99', /Definition 99/],
    ['Lean source', /theorem power/],
    ['Public import', /#print axioms Arche.Cues.classifier/],
    ['Proof guide', /M022\/S.p224-227/]
  ]) {
    const arrival = Promise.race([
      page.waitForEvent('popup').then(tab => ({ tab })),
      page.waitForEvent('download').then(download => ({ download }))
    ])
    await page.getByRole('link',{name, exact:true}).press('Enter')
    const {tab,download} = await arrival
    if (tab) {
      assert.equal(await tab.evaluate(() => window.opener === null), true)
      assert.match(await tab.locator('body').innerText(), pattern)
      await tab.close()
    } else {
      let content = ''
      for await (const chunk of await download.createReadStream()) content += chunk
      assert.match(content, pattern)
    }
  }
  await fits(page)
  await follow(page, /resume my extra point/i)
  assert.equal(await draft.inputValue(), 'Can East lift?')
  assert.doesNotMatch(await read(page), /1 ↦ Sun/)
})
