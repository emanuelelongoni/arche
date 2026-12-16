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
  await p.goto(pathToFileURL('library/study/cyclic-tor.html').href + '#' + entry)
  return p
}
const reveal = (region, name) => region.getByText(name).press('Enter')
const visit = (region, name) => region.getByRole('link',{name}).press('Enter')
const fits = async p => assert.ok(await p.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

for (const scripts of [true,false]) {
  test('work out the missing inputs first, then recover them in degree one, scripts '+scripts, async t => {
    const p = await open(t,'echo',scripts)
    const echo = p.getByRole('region',{name:/echo/i})
    assert.match(await echo.innerText(), /six.*eight.*right.*left.*kernel.*resolution.*Tor/is)
    const note = echo.getByRole('textbox')
    await note.fill('Does every mark disappear?')
    assert.doesNotMatch(await echo.innerText(),/0 and 4|d = gcd/)
    await reveal(echo,/^Hint 1/)
    assert.doesNotMatch(await echo.innerText(),/0 and 4|d = gcd/)
    await reveal(echo,/^Hint 2/)
    assert.doesNotMatch(await echo.innerText(),/0 and 4|d = gcd/)
    if (scripts) assert.equal(await p.evaluate(() => window.find('0 and 4')),false)
    await reveal(echo,/^Compare/)
    assert.match(await echo.innerText(),/1 ⊗ x.*6x.*0 and 4.*24.*injective.*degree 2.*boundaries.*Tor.*C₂/is)
    assert.equal(await note.inputValue(),'Does every mark disappear?')
    await fits(p)
  })
}

for (const scripts of [true,false]) {
  test('enter a new dial directly and vary its order before returning, scripts '+scripts, async t => {
    const p = await open(t,'swap',scripts)
    const swap = p.getByRole('region',{name:/swap/i})
    assert.match(await swap.innerText(), /five.*nine.*positive.*right.*left.*gcd.*Tor/is)
    await swap.getByRole('textbox').fill('Five should lose fewer inputs')
    await reveal(swap,/^Hint 1/)
    assert.doesNotMatch(await swap.innerText(), /n′|C₃/)
    await reveal(swap,/^Hint 2/)
    assert.doesNotMatch(await swap.innerText(), /C₃/)
    await reveal(swap,/^Check/)
    assert.match(await swap.innerText(),/d = gcd.*coprime.*n′.*injective.*Tor.*C₁.*0, 3, 6.*C₃/is)
    await fits(p)
    await visit(swap,/Return to the taps/)
    assert.match(p.url(),/#echo$/)
    await p.getByRole('radio',{name:/know tensor/}).check()
    const echo = p.getByRole('region',{name:/echo/i})
    assert.match(await echo.innerText(),/degree 0.*degree 1/is)
    assert.equal(await echo.getByRole('textbox').inputValue(),'')
    await visit(echo,/Swap the dial/)
    assert.equal(await swap.getByRole('textbox').inputValue(),'Five should lose fewer inputs')
  })
}

for (const scripts of [true,false]) {
  test('visit the counters and sources by keyboard with both notes intact, scripts '+scripts, async t => {
    const {readFile} = require('node:fs/promises')
    const p = await open(t,'echo',scripts)
    const notes = p.getByRole('textbox')
    await notes.nth(0).fill('Which turn?')
    await notes.nth(1).fill('What if m is prime?')
    async function inspect(name, pattern) {
      const [tab] = await Promise.all([p.waitForEvent('popup'),visit(p,name)])
      await tab.waitForLoadState()
      assert.match(tab.url(),pattern)
      await tab.close()
      assert.equal(await notes.nth(0).inputValue(),'Which turn?')
      assert.equal(await notes.nth(1).inputValue(),'What if m is prime?')
    }
    await inspect(/the counters/,/balance\.html$/)
    await reveal(p,/^Sources and checks/)
    await inspect(/Aluffi VIII/,/A\.p531-534\.cyclic-tor\.json$/)
    for (const [name, pattern] of [
      ['Aluffi VIII',/Example 2\.11/], ['Readings', /Arche\.CyclicTor\.calibrate/],
      ['Tensor map',/Arche\.CyclicTor\.trace/], ['Collision',/refutes: mod\.tor\.preserve/],
      ['Resolution',/Arche\.CyclicTor\.row/], ['Cycles',/Arche\.CyclicTor\.recover/],
      ['Spacing',/Arche\.CyclicTor\.spacing/], ['Cyclic answer',/Arche\.CyclicTor\.cyclic/],
      ['Taps',/Arche\.CyclicTor\.echo/], ['New dials',/Arche\.CyclicTor\.swap/],
      ['Lean source', /ProjectiveResolution/], ['Import checks',/import Arche/],
      ['Proof guide',/A\.xVIII\.2\.15/]
    ]) {
      const link = p.getByRole('link',{name,exact:true})
      assert.equal(await link.getAttribute('target'),'_blank')
      assert.match(await link.getAttribute('rel'),/noopener/)
      assert.match(await readFile(new URL(await link.getAttribute('href'),p.url()),'utf8'),pattern)
    }
    await fits(p)
  })
}
