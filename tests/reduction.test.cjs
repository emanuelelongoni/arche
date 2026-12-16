const {test} = require('node:test')
const assert = require('node:assert/strict')
const {pathToFileURL} = require('node:url')
const {chromium} = require('playwright')

async function open(t, entry, scripts) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({offline: true, javaScriptEnabled: scripts,
    viewport: {width: 320, height: 720}})
  context.setDefaultTimeout(3000)
  context.on('request', req => assert.equal(new URL(req.url()).protocol, 'file:'))
  const page = await context.newPage()
  await page.goto(pathToFileURL('library/study/reduction.html').href + '#' + entry)
  return page
}

const read = region => region.innerText()
const reveal = (region, name) => region.getByText(name).press('Enter')
const visit = (region, name) => region.getByRole('link', {name}).press('Enter')
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

for (const scripts of [true, false]) {
  test('sort three originals before seeing a factorisation, scripts ' + scripts, async t => {
    const page = await open(t,'three',scripts)
    const task = page.getByRole('region',{name:/three/i})
    assert.match(await read(task),/ℤ\[X\].*X² \+ X \+ 1.*3X² \+ 3X \+ 3.*2X³ \+ 3X² \+ 3X \+ 1.*modulo 2.*irreducible/is)
    const draft = task.getByRole('textbox')
    await draft.fill('Can a whole factor disappear?')
    const [tab] = await Promise.all([page.waitForEvent('popup'), visit(task,/constant factors/i)])
    await tab.waitForLoadState()
    assert.match(tab.url(),/content.html#line$/)
    await tab.close()
    await reveal(task,/^Hint 1/)
    assert.doesNotMatch(await read(task),/2X \+ 1|3A/)
    await reveal(task,/^Hint 2/)
    assert.doesNotMatch(await read(task),/\(2X \+ 1\)A/)
    if (scripts) assert.equal(await page.evaluate(() => window.find('(2X + 1)A')),false)
    await reveal(task,/^Compare/)
    assert.match(await read(task),/0.*1.*root.*3A.*content.*\(2X \+ 1\)A.*degree.*primitive.*irreducible/is)
    assert.equal(await draft.inputValue(),'Can a whole factor disappear?')
    await fits(page)
  })
}

for (const scripts of [true,false]) {
  test('construct a repair directly, then return to the parity question, scripts ' + scripts, async t => {
    const page = await open(t,'repair',scripts)
    const task = page.getByRole('region',{name:/prime/i})
    assert.match(await read(task),/primitive.*ℤ\[X\].*3.*degree.*2.*irreducible.*5.*converse/is)
    const note = task.getByRole('textbox')
    await note.fill('Test leading coefficient 3')
    assert.doesNotMatch(await read(task),/3X² \+ X \+ 1|\(X − 1\)/)
    await reveal(task,/^Hint 1/)
    assert.doesNotMatch(await read(task),/3X² \+ X \+ 1/)
    await reveal(task,/^Hint 2/)
    assert.doesNotMatch(await read(task),/\(X − 1\)/)
    await reveal(task,/^One construction/)
    assert.match(await read(task),/3X² \+ X \+ 1.*X \+ 1.*degree.*0.*1.*irreducible.*\(X − 1\)\(3X − 1\).*nonunits.*sufficient/is)
    await fits(page)
    await visit(task,/three originals/i)
    assert.match(page.url(),/#three$/)
    assert.equal(await page.getByRole('region',{name:/three/i}).getByRole('textbox').inputValue(),'')
    await visit(page,/choose a prime/i)
    assert.match(page.url(),/#repair$/)
    assert.equal(await note.inputValue(),'Test leading coefficient 3')
  })
}

test('the short route keeps its conventions and the proof by contrapositive', async t => {
  const page = await open(t,'three',true)
  await page.getByRole('radio',{name:/know the definitions/i}).check()
  const task = page.getByRole('region',{name:/three/i})
  assert.match(await read(task),/nonzero nonunit.*degree addition.*5\.3/is)
  await reveal(task,/^Compare/)
  assert.match(await read(task),/5\.15.*highest exponent.*divide.*constant factor.*coefficient.*d \+ e.*nonunits/is)
  await fits(page)
})

for (const scripts of [true,false]) {
  test('inspect the source in a new tab and resume both notes, scripts ' + scripts, async t => {
    const page = await open(t,'repair',scripts)
    const {readFile} = require('node:fs/promises')
    const notes = page.getByRole('textbox')
    await notes.nth(0).fill('Which constant survives?')
    await notes.nth(1).fill('Try another prime')
    await reveal(page,/^Sources and checks/)
    for (const [name, pattern] of [
      ['Binary example', /Example 5\.4/],
      ['Proposition 5.15', /Proof of Proposition 5\.15/],
      ['General argument', /Arche\.Reduction\.testPrime/],
      ['Scalar witness', /refutes: ring\.reduction\.content/],
      ['Degree witness', /refutes: ring\.reduction\.degree/],
      ['Converse witness', /refutes: ring\.reduction\.converse/],
      ['Three originals', /Arche\.Reduction\.threeCheck/],
      ['Choice of prime', /Arche\.Reduction\.repairCheck/],
      ['Lean source', /theorem keepBoth/],
      ['Import checks', /import Arche/],
      ['Proof guide', /A\.xV\.5\.5/]
    ]) {
      const link = page.getByRole('link',{name,exact:true})
      assert.equal(await link.getAttribute('target'), '_blank')
      assert.match(await link.getAttribute('rel'), /noopener/)
      assert.match(await readFile(new URL(await link.getAttribute('href'), page.url()),'utf8'),pattern)
    }
    const [tab] = await Promise.all([page.waitForEvent('popup'),visit(page,/^Proposition 5\.15$/)])
    await tab.waitForLoadState()
    assert.match(tab.url(),/A\.p310-313\.reduction\.json$/)
    await tab.close()
    assert.equal(await notes.nth(0).inputValue(),'Which constant survives?')
    assert.equal(await notes.nth(1).inputValue(),'Try another prime')
    await fits(page)
  })
}
