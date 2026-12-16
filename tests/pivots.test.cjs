const {test} = require('node:test')
const assert = require('node:assert/strict')
const {chromium} = require('playwright')
const {pathToFileURL} = require('node:url')

async function entry(t, key, javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({offline: true, javaScriptEnabled,
    viewport: {width: 320, height: 700}})
  context.setDefaultTimeout(2500)
  context.on('request', r => assert.equal(new URL(r.url()).protocol, 'file:'))
  const p = await context.newPage()
  await p.goto(pathToFileURL('library/study/pivots.html').href + '#' + key)
  return p
}

const read = (scope, name) => scope.getByText(name).press('Enter')
const go = (scope, name) => scope.getByRole('link', {name}).press('Enter')
const fits = async p => assert.ok(await p.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('predict before seeing the exchange, then recover the original sign', async t => {
  const p = await entry(t, 'sign')
  const s = p.getByRole('region', {name: /sign/i})
  assert.match(await s.innerText(), /0, 2, 1.*1, 3, 2.*2, 8, 7.*pivot/is)
  const note = s.getByRole('textbox')
  await note.fill('Does zero mean stop?')
  assert.equal(await p.evaluate(() => window.find('−4')), false)
  await read(s, /^Sign hint 1/)
  assert.doesNotMatch(await s.innerText(), /−4|0, 0, 2/)
  await read(s, /^Sign hint 2/)
  await read(s, /^Balance/)
  assert.match(await s.innerText(), /0, 2, 3.*0, 0, 2.*1 × 2 × 2.*−4/is)
  await go(s, /resume/i)
  assert.ok(await note.evaluate(el => el === document.activeElement))
  assert.equal(await note.inputValue(), 'Does zero mean stop?')
  await fits(p)
})

test('recover all three rules directly from alternation in any characteristic', async t => {
  const p = await entry(t, 'rules', false)
  const s = p.getByRole('region', {name: /three moves/i})
  assert.match(await s.innerText(), /field.*linear.*equal.*scal.*exchang.*add/is)
  await read(s, /^Rules hint 1/)
  assert.doesNotMatch(await s.innerText(), /u \+ v/)
  await read(s, /^Rules hint 2/)
  await read(s, /^Derive the rules/)
  assert.match(await s.innerText(), /c = 0.*u \+ v.*D\(v, u\).*two.*D\(v, v\)/is)
  await go(s, /apply.*sign/i)
  assert.match(p.url(), /#sign$/)
  await fits(p)
})

test('replace one entry, keep determinant accounting and locate the failed division', async t => {
  const p = await entry(t, 'last')
  const s = p.getByRole('region', {name: /last pivot/i})
  assert.match(await s.innerText(), /rational.*0, 2, 1.*1, 3, 2.*2, 8, 5.*invertib.*t = 0/is)
  await read(s, /^Last hint 1/)
  assert.doesNotMatch(await s.innerText(), /−2t/)
  await read(s, /^Last hint 2/)
  await read(s, /^Try to normalise/)
  assert.match(await s.innerText(), /0, 0, t.*−2t.*t ≠ 0.*1 ?\/ ?t.*zero row/is)
  await go(s, /return.*prediction/i)
  assert.match(p.url(), /#prediction$/)
  await fits(p)
})

test('enter at uniqueness with no square or inversion hypothesis', async t => {
  const p = await entry(t, 'unique')
  const s = p.getByRole('region', {name: /reduced/i})
  assert.match(await s.innerText(), /field.*zero rows.*pivot.*combination.*both directions/is)
  await read(s, /^Form hint 1/)
  assert.doesNotMatch(await s.innerText(), /P acts/)
  await read(s, /^Form hint 2/)
  await read(s, /^Compare the columns/)
  assert.match(await s.innerText(), /first.*differ.*both.*pivot.*earlier.*free.*P.*reverse/is)
  await fits(p)
})

test('Roman 12.5 keeps both questions intact and distinguishes the changed matrix', async t => {
  const p = await entry(t, 'swap', false)
  const s = p.getByRole('region', {name: /12\.5/})
  assert.match(await s.innerText(), /0, 1.*1, 0.*no LU.*upward/is)
  await read(s, /^Swap hint 1/)
  assert.doesNotMatch(await s.innerText(), /ax = 1/)
  await read(s, /^Swap hint 2/)
  await read(s, /^Test both/)
  assert.match(await s.innerText(), /a = 0.*ax = 1.*1, 1.*0, −1.*changed/is)
  await fits(p)
})

test('Roman 12.6 makes a free lower entry coexist with a forced reduced matrix', async t => {
  const p = await entry(t, 'choice')
  const s = p.getByRole('region', {name: /12\.6/})
  assert.match(await s.innerText(), /LU.*unique.*diagonal/is)
  await read(s, /^Choice hint 1/)
  assert.doesNotMatch(await s.innerText(), /third row/)
  await read(s, /^Choice hint 2/)
  await read(s, /^Compare two/)
  assert.match(await s.innerText(), /1, 0, 0.*zero.*x = 0.*x = 1.*reduced/is)
  await go(s, /uniqueness/i)
  assert.match(p.url(), /#unique$/)
  await fits(p)
})

for (const scripts of [true, false]) {
  test('inspect the proof by keyboard and recover the same hint and notes, scripts ' + scripts, async t => {
    const p = await entry(t, 'swap', scripts)
    const s = p.getByRole('region', {name: /12\.5/})
    const note = s.getByRole('textbox')
    await note.fill('Does the order of the steps matter?')
    await read(s, /^Swap hint 1/)
    await read(p, /^Sources and evidence/)
    const link = p.getByRole('link', {name: 'Lean certificate'})
    assert.equal(await link.getAttribute('target'), '_blank')
    assert.match(await link.getAttribute('rel'), /noopener/)
    const visit = Promise.race([
      p.waitForEvent('popup').then(tab => ({tab})),
      p.waitForEvent('download').then(download => ({download})),
      p.waitForEvent('framenavigated').then(() => assert.fail('Lost the question'))
    ])
    await link.press('Enter')
    const {tab, download} = await visit
    if (tab) {
      assert.equal(await tab.evaluate(() => window.opener === null), true)
      assert.match(await tab.locator('body').innerText(), /theorem upwards/)
      await tab.close()
    } else {
      const {readFile} = require('node:fs/promises')
      assert.match(await readFile(await download.path(), 'utf8'), /theorem upwards/)
    }
    assert.match(p.url(), /#swap$/)
    assert.match(await s.innerText(), /which column/i)
    assert.doesNotMatch(await s.innerText(), /ax = 1/)
    assert.equal(await note.inputValue(), 'Does the order of the steps matter?')
    await go(s, /resume/i)
    assert.ok(await note.evaluate(el => el === document.activeElement))
    await fits(p)
  })
}

test('follow the finite-field application and go back to the unresolved comparison', async t => {
  const p = await entry(t, 'sign')
  await go(p, /^Reduced forms$/)
  const s = p.getByRole('region', {name: /reduced/i})
  const note = s.getByRole('textbox')
  await note.fill('What if the first difference is a free column?')
  assert.doesNotMatch(await s.innerText(), /selects|freeze the earlier/i)
  await read(s, /^After the comparison/)
  const link = s.getByRole('link', {name: /counting problem/i})
  const visit = Promise.race([
    p.waitForEvent('popup').then(tab => ({tab})),
    p.waitForEvent('download').then(download => ({download}))
  ])
  await link.press('Enter')
  const {tab, download} = await visit
  if (tab) {
    await tab.waitForLoadState()
    assert.match(await tab.locator('body').innerText(), /x\.grp\.linear\.order-of-gl\.19/)
    await tab.close()
  } else {
    const {readFile} = require('node:fs/promises')
    assert.match(await readFile(await download.path(), 'utf8'), /x\.grp\.linear\.order-of-gl\.19/)
  }
  await go(s, /resume my comparison/i)
  assert.ok(await note.evaluate(el => el === document.activeElement))
  assert.match(await note.inputValue(), /free column/)
  await fits(p)
})

test('read the rules without opening either hint or using a determinant criterion', async t => {
  const p = await entry(t, 'rules')
  const s = p.getByRole('region', {name: /three moves/i})
  const question = await s.innerText()
  assert.match(question, /invertible.*AB = BA = I.*identity.*need.*invertible/is)
  assert.doesNotMatch(question, /nonzero determinant|determinant is nonzero|D\(u, v\)/i)
  await read(s, /^Derive the rules/)
  assert.match(await s.innerText(), /rows u and v.*D\(u, v\).*determinant.*fixed.*D\(u \+ v, u \+ v\)/is)
  await fits(p)
})
