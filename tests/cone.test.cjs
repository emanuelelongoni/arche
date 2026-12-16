const {test} = require('node:test')
const assert = require('node:assert/strict')
const {pathToFileURL} = require('node:url')
const {chromium} = require('playwright')

async function open(t, entry, scripts) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({offline:true, javaScriptEnabled:scripts,
    viewport:{width:320,height:710}})
  context.setDefaultTimeout(3000)
  context.on('request', req => assert.equal(new URL(req.url()).protocol,'file:'))
  const page = await context.newPage()
  await page.goto(pathToFileURL('library/study/cone.html').href + '#' + entry)
  return page
}
const reveal = (region, name) => region.getByText(name).press('Enter')
const visit = (region, name) => region.getByRole('link',{name}).press('Enter')
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

for (const scripts of [true,false]) {
  test('choose the sign, test a missed mark and chase it back to the square, scripts '+scripts, async t => {
    const p = await open(t,'fold',scripts)
    const fold = p.getByRole('region',{name:/square/i})
    assert.match(await fold.innerText(), /degrees 0 and 1.*increase.*cone.*sign.*cohomology.*connecting/is)
    assert.ok(await fold.getByRole('img',{name:/three.*six.*identity.*doubl/i}).isVisible())
    const note = fold.getByRole('textbox')
    await note.fill('Does mark one have a preimage?')
    assert.doesNotMatch(await fold.innerText(),/12|parity|even integers/)
    await reveal(fold,/^Hint 1/)
    assert.doesNotMatch(await fold.innerText(),/12|parity|even integers/)
    await reveal(fold,/^Hint 2/)
    assert.doesNotMatch(await fold.innerText(),/12|even integers/)
    if (scripts) assert.equal(await p.evaluate(() => window.find('even integers')),false)
    await reveal(fold,/^Compare/)
    assert.match(await fold.innerText(),/−3x.*12.*H⁻¹.*H⁰.*even integers.*ℤ\/2.*connecting.*\[2\].*\[−2\].*quasi/is)
    assert.equal(await note.inputValue(),'Does mark one have a preimage?')
    await fits(p)
  })
}

for (const scripts of [true,false]) {
  test('enter the inverse challenge first and then recover the missing mark, scripts '+scripts, async t => {
    const p = await open(t,'undo',scripts)
    const undo = p.getByRole('region',{name:/inverse/i})
    assert.match(await undo.innerText(),/degrees 0 and 1.*strict.*homotopy.*quasi.*zero.*ℤ\/3/is)
    await undo.getByRole('textbox').fill('Can I choose representatives additively?')
    await reveal(undo,/^Hint 1/)
    assert.doesNotMatch(await undo.innerText(), /3g|torsion|zero on 1/)
    await reveal(undo,/^Hint 2/)
    assert.doesNotMatch(await undo.innerText(), /3g|torsion/)
    await reveal(undo,/^Compare/)
    assert.match(await undo.innerText(), /zero homotopies.*cycle.*boundary.*identity.*zero.*3g.*contradiction/is)
    await fits(p)
    await visit(undo,/Back to the square/)
    assert.match(p.url(),/#fold$/)
    await p.getByRole('radio',{name:/I know cohomology/}).check()
    const fold = p.getByRole('region',{name:/square/i})
    assert.match(await fold.innerText(),/ker d.*im d/)
    assert.equal(await fold.getByRole('textbox').inputValue(),'')
    await visit(fold,/Test three/)
    assert.equal(await undo.getByRole('textbox').inputValue(),'Can I choose representatives additively?')
  })
}

for (const scripts of [true,false]) {
  test('inspect the calculation and its source by keyboard with both notes intact, scripts '+scripts, async t => {
    const {readFile} = require('node:fs/promises')
    const p = await open(t,'fold',scripts)
    const notes = p.getByRole('textbox')
    await notes.nth(0).fill('Which lift?')
    await notes.nth(1).fill('Try an additive choice')
    async function inspect(name, pattern) {
      const [tab] = await Promise.all([p.waitForEvent('popup'),visit(p,name)])
      await tab.waitForLoadState()
      assert.match(tab.url(),pattern)
      await tab.close()
      assert.equal(await notes.nth(0).inputValue(),'Which lift?')
      assert.equal(await notes.nth(1).inputValue(),'Try an additive choice')
    }
    await inspect(/visit the counters/,/balance\.html$/)
    await inspect(/visit the tensor/,/cyclic-tor\.html#echo$/)
    await reveal(p,/^Sources and proofs/)
    await inspect(/Aluffi IX/,/A\.p626-629\.cone\.json$/)
    await inspect(/Proof guide/,/cone\.md$/)
    for (const [name, pattern] of [
      ['Aluffi IX',/Proposition 4\.1/], ['Integer square',/Arche\.Cone\.fold/],
      ['Changed sign',/refutes: mod\.cone\.positive/], ['Three groups',/Arche\.Cone\.parity/],
      ['Short row',/Arche\.Cone\.row/], ['All lifts',/Arche\.Cone\.lift/],
      ['Connecting maps',/Arche\.Cone\.connect/], ['Implications',/Arche\.Cone\.implications/],
      ['Identity row',/refutes: mod\.cone\.strict/], ['Reduction',/refutes: mod\.cone\.weak/],
      ['Marks', /Arche\.Cone\.marks/], ['Inverses', /Arche\.Cone\.undo/],
      ['Lean source', /theorem connect/], ['Public import',/import Arche/],
      ['Proof guide',/A\.xIX\.4\.1/]
    ]) {
      const link = p.getByRole('link',{name,exact:true})
      assert.equal(await link.getAttribute('target'),'_blank')
      assert.match(await link.getAttribute('rel'),/noopener/)
      assert.match(await readFile(new URL(await link.getAttribute('href'),p.url()),'utf8'),pattern)
    }
    await fits(p)
  })
}
