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
  const p = await context.newPage()
  await p.goto(pathToFileURL('library/study/column-lift.html').href + '#' + entry)
  return p
}
const reveal = (region, name) => region.getByText(name).press('Enter')
const visit = (region, name) => region.getByRole('link',{name}).press('Enter')
const fits = async p => assert.ok(await p.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

for (const scripts of [true,false]) {
  test('try a pulse, correct its lift, and check its actual total group, scripts '+scripts, async t => {
    const p = await open(t,'pulse',scripts)
    const pulse = p.getByRole('region',{name:/pulse/i})
    assert.match(await pulse.innerText(), /C₂.*C₈.*C₄.*−2.*filtration.*differential.*total/is)
    const note = pulse.getByRole('textbox')
    await note.fill('Does cancellation always work?')
    assert.doesNotMatch(await pulse.innerText(), /d₂\(1\)|c \+ 2d/)
    await reveal(pulse,/^Hint 1/)
    assert.doesNotMatch(await pulse.innerText(), /d₂\(1\)|c \+ 2d/)
    await reveal(pulse,/^Hint 2/)
    assert.doesNotMatch(await pulse.innerText(), /d₂\(1\)|c \+ 2d/)
    if (scripts) assert.equal(await p.evaluate(() => window.find('d₂(1)')),false)
    await reveal(pulse,/^Compare/)
    assert.match(await pulse.innerText(), /4a − 2b.*d₁.*d₂\(1\) = 2.*E∞.*H¹.*c \+ 2d.*H².*even/is)
    assert.equal(await note.inputValue(),'Does cancellation always work?')
    await fits(p)
  })
}

for (const scripts of [true,false]) {
  test('enter two lamps directly and take a no-history return, scripts '+scripts, async t => {
    const p = await open(t,'lamps',scripts)
    const lamps = p.getByRole('region',{name:/lamps/i})
    assert.match(await lamps.innerText(), /C₂.*C₄.*filtration.*isomorph/is)
    await lamps.getByRole('textbox').fill('Can I detect a carry?')
    await reveal(lamps,/^Hint 1/)
    await reveal(lamps,/^Hint 2/)
    assert.doesNotMatch(await lamps.innerText(),/injectivity/)
    await reveal(lamps,/^Check/)
    assert.match(await lamps.innerText(),/parity.*second.*double.*injectivity.*2d/is)
    await fits(p)
    await visit(lamps,/Return to the pulse/)
    assert.match(p.url(),/#pulse$/)
    await p.getByRole('radio',{name:/know filtered/}).check()
    const pulse = p.getByRole('region',{name:/pulse/i})
    assert.match(await pulse.innerText(),/signed.*E₁.*connecting class/is)
    assert.equal(await pulse.getByRole('textbox').inputValue(),'')
    await visit(pulse,/Try two lamps/)
    assert.equal(await lamps.getByRole('textbox').inputValue(),'Can I detect a carry?')
  })
}

for (const scripts of [true,false]) {
  test('visit source and evidence by keyboard then resume both attempts, scripts '+scripts, async t => {
    const {readFile} = require('node:fs/promises')
    const p = await open(t,'pulse',scripts)
    const notes = p.getByRole('textbox')
    await notes.nth(0).fill('Does parity see the cost?')
    await notes.nth(1).fill('Can I test a second lift?')
    async function inspect(name, pattern) {
      const [tab] = await Promise.all([p.waitForEvent('popup'),visit(p,name)])
      await tab.waitForLoadState()
      assert.match(tab.url(),pattern)
      await tab.close()
      assert.equal(await notes.nth(0).inputValue(),'Does parity see the cost?')
      assert.equal(await notes.nth(1).inputValue(),'Can I test a second lift?')
    }
    await inspect(/Change the switches/,/carry\.html$/)
    await reveal(p,/^Sources and checks/)
    await inspect(/Column filtration/,/A\.p712-715\.column-lift\.json$/)
    await inspect(/Horizontal exercise/,/A\.xIX\.9\.10\.json$/)
    for (const [name, pattern] of [
      ['Exercise record', /A\.xIX\.9\.9/], ['Incoming arrow', /Arche\.ColumnLift\.early/],
      ['Stability test', /Arche\.ColumnLift\.deadline/], ['Column filtration',/Remark 9\.4/], ['Horizontal exercise', /#277/],
      ['Arrows',/Arche\.ColumnLift\.wire/], ['Pages',/Arche\.ColumnLift\.pages/],
      ['Cohomology',/Arche\.ColumnLift\.cohomology/], ['Layers',/Arche\.ColumnLift\.compareLayers/],
      ['Witness',/refutes: mod\.columns\.unique/], ['Pulse',/Arche\.ColumnLift\.pulse/],
      ['Lamps',/Arche\.ColumnLift\.lamps/], ['Lean source', /QuotientAddGroup\.eq_iff_sub_mem/],
      ['Import checks',/import Arche/], ['Proof guide',/M079\.q09/]
    ]) {
      const link = p.getByRole('link',{name,exact:true})
      assert.equal(await link.getAttribute('target'),'_blank')
      assert.match(await link.getAttribute('rel'),/noopener/)
      assert.match(await readFile(new URL(await link.getAttribute('href'),p.url()),'utf8'),pattern)
    }
    await fits(p)
  })
}

for (const scripts of [true,false]) {
  test('enter IX.9.9 cold and check the printed direction, scripts '+scripts, async t => {
    const p = await open(t,'deadline',scripts)
    const deadline = p.getByRole('region',{name:/9\.9/})
    assert.match(await deadline.innerText(),/first.quadrant.*r > j \+ 1.*i \+ r.*j \+ 1 − r/is)
    const note = deadline.getByRole('textbox')
    await note.fill('Does the source still fit?')
    await reveal(deadline,/^Hint 1/)
    await reveal(deadline,/^Hint 2/)
    assert.doesNotMatch(await deadline.innerText(), /d₂\(1\)|C₄/)
    await reveal(deadline,/^Inspect/)
    assert.match(await deadline.innerText(), /i − r.*\(2,0\).*C₄.*d₂\(1\).*C₂.*double/is)
    await fits(p)
    await visit(deadline,/Calculate the example/)
    assert.match(p.url(),/#pulse$/)
    await visit(p.getByRole('region',{name:/pulse/i}),/Exercise IX\.9\.9/)
    assert.equal(await note.inputValue(),'Does the source still fit?')
  })
}
