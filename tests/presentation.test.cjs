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
  await page.goto(pathToFileURL('library/study/presentation.html').href + '#' + entry)
  return page
}

const reveal = (region, name) => region.getByText(name).press('Enter')
const visit = (region, name) => region.getByRole('link', {name}).press('Enter')
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

for (const scripts of [true,false]) {
  test('classify walks and test two destinations, scripts ' + scripts, async t => {
    const page = await open(t,'walk',scripts)
    const walk = page.getByRole('region',{name:/walk/i})
    assert.match(await walk.innerText(),/\(2, 2\).*\(4, 10\).*\(8, 14\).*\(8, 12\).*bases.*invariant factors/is)
    const note = walk.getByRole('textbox')
    await note.fill('What stays fixed when I walk?')
    assert.doesNotMatch(await walk.innerText(), /y − x|C₂ × C₆/)
    await reveal(walk,/^Hint 1/)
    assert.doesNotMatch(await walk.innerText(), /y − x|C₂ × C₆/)
    await reveal(walk,/^Hint 2/)
    assert.doesNotMatch(await walk.innerText(), /C₂ × C₆/)
    if (scripts) assert.equal(await page.evaluate(() => window.find('C₂ × C₆')),false)
    await reveal(walk,/^Compare/)
    assert.match(await walk.innerText(), /\(−2, 1\).*\(1, 1\).*\(2u, 6v\).*kernel.*y − x.*C₂ × C₆.*2 ∣ 6.*\(8, 14\).*\(8, 12\)/is)
    assert.equal(await note.inputValue(),'What stays fixed when I walk?')
    await fits(page)
  })
}

for (const scripts of [true,false]) {
  test('enter the gear problem directly, change scalars, return to the walk, scripts ' + scripts, async t => {
    const page = await open(t,'gear',scripts)
    const gear = page.getByRole('region',{name:/gear/i})
    assert.match(await gear.innerText(), /\(2, 0\).*\(0, 10\).*\(0, 20\).*rank.*ℚ.*cokernel.*ℤ/is)
    const note = gear.getByRole('textbox')
    await note.fill('Does the half turn count?')
    assert.doesNotMatch(await gear.innerText(), /40|C₂₀/)
    await reveal(gear,/^Hint 1/)
    assert.doesNotMatch(await gear.innerText(), /40|C₂₀/)
    await reveal(gear,/^Hint 2/)
    assert.doesNotMatch(await gear.innerText(), /40|C₂₀/)
    await reveal(gear,/^Check/)
    assert.match(await gear.innerText(),/s\/10.*s\/20.*rank 2.*C₂ × C₁₀.*C₂ × C₂₀.*40.*isomorph.*\(0, 10\)/is)
    await fits(page)
    await visit(gear,/return to the walk/i)
    assert.match(page.url(),/#walk$/)
    await page.getByRole('radio',{name:/know quotients/i}).check()
    const walk = page.getByRole('region',{name:/walk/i})
    assert.match(await walk.innerText(),/column vectors.*ℤ².*integer coordinates.*invariant factor/is)
    assert.equal(await walk.getByRole('textbox').inputValue(),'')
    await visit(walk,/gear problem/i)
    assert.match(page.url(),/#gear$/)
    assert.equal(await note.inputValue(),'Does the half turn count?')
  })
}

for (const scripts of [true,false]) {
  test('visit coordinates and inspect the evidence by keyboard, scripts ' + scripts, async t => {
    const page = await open(t,'walk',scripts)
    const {readFile} = require('node:fs/promises')
    const notes = page.getByRole('textbox')
    await notes.nth(0).fill('Reachability?')
    await notes.nth(1).fill('Whole clicks only')
    async function inspect(name, path) {
      const [tab] = await Promise.all([page.waitForEvent('popup'),visit(page,name)])
      await tab.waitForLoadState()
      assert.match(tab.url(),path)
      await tab.close()
      assert.equal(await notes.nth(0).inputValue(),'Reachability?')
      assert.equal(await notes.nth(1).inputValue(),'Whole clicks only')
    }
    await inspect(/mixing desk/i,/coordinates\.html#desks$/)
    await reveal(page,/^Sources and checks/)
    await inspect(/^Aluffi VI$/,/A\.p368-371\.presentation\.json$/)
    for (const [name, pattern] of [
      ['Aluffi VI', /Proposition 4\.13/],
      ['Change of coordinates', /Arche\.Presentation\.transport/],
      ['Two remainders', /Arche\.Presentation\.diagonal/],
      ['Reduction', /Arche\.Presentation\.reduce/],
      ['Colour rule', /Arche\.Presentation\.colours/],
      ['Rank witness', /refutes: mod\.present\.rank/],
      ['Walk solution', /Arche\.Presentation\.walk/],
      ['Gear solution', /Arche\.Presentation\.gear/],
      ['Lean source', /theorem rankWitness/],
      ['Import checks', /import Arche/],
      ['Proof guide', /A\.xVI\.4\.16/]
    ]) {
      const link = page.getByRole('link',{name,exact:true})
      assert.equal(await link.getAttribute('target'), '_blank')
      assert.match(await link.getAttribute('rel'), /noopener/)
      assert.match(await readFile(new URL(await link.getAttribute('href'), page.url()),'utf8'),pattern)
    }
    await fits(page)
  })
}
