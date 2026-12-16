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
  await page.goto(pathToFileURL('library/study/bidual.html').href + anchor)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const follow = (page, name) => page.getByRole('link', { name }).press('Enter')
const field = (page, name) => page.getByRole('textbox', { name })
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

async function excursion(p, name, url, resume, note) {
  const before = await note.inputValue()
  const [tab] = await Promise.all([p.waitForEvent('popup'), follow(p, name)])
  await tab.waitForLoadState()
  assert.match(tab.url(), url)
  assert.ok(await tab.evaluate(() => document.getElementById(location.hash.slice(1)) !== null))
  await tab.close()
  await follow(p, resume)
  assert.ok(await note.evaluate(el => document.activeElement === el))
  assert.equal(await note.inputValue(), before)
}

for (const known of [false, true]) {
  test('compare the same two inputs after replacing a basis, familiar with dual vectors ' + known, async t => {
    const p = await open(t,'#unit')
    if (known) await p.getByRole('radio', { name: /know dual/i }).check()
    const note = field(p, /my reading/i)
    await note.fill('Does the output scale with the unit?')
    assert.equal((await read(p)).includes('Count in steps'), !known)
    assert.match(await read(p), /b = 1.*b = 2.*x = y = 1/s)
    assert.equal(await p.evaluate(() => window.find('1/4')), false)
    await excursion(p,/try one coefficient/i,/basis-extension\.html#functional$/, /resume my reading/i, note)
    await reveal(p,/^Unit hint 1/)
    await reveal(p,/^Unit hint 2/)
    assert.doesNotMatch(await read(p), /1\/4/)
    await reveal(p,/^Compare the readings/)
    assert.match(await read(p), /1\/2.*1\/2.*1\/4.*basis/s)
    await fits(p)
  })
}

test('start on the square without seeing any ruler calculation, with scripts disabled', async t => {
  const p = await open(t,'#square',false)
  const region = p.getByRole('region',{ name:/bring a ruler/i })
  assert.ok((await region.boundingBox()).y < 100)
  assert.match(await region.innerText(), /linear.*dual.*V\*.*f ∶ V → W.*f\*.*f\*\*.*finite.*equivalence/is)
  const note = field(p,/my square/i)
  await note.fill('Does the proof use a finite sum?')
  await excursion(p,/try a functor/i,/forget\.html#marks$/, /resume my square/i, note)
  await reveal(p,/^Square hint 1/)
  await reveal(p,/^Square hint 2/)
  assert.doesNotMatch(await read(p),/k\(f\(v\)\)|1\/4/)
  await reveal(p,/^Follow both paths/)
  assert.ok(await p.getByRole('img',{name:/V.*f.*W.*V\*\*.*f\*\*.*W\*\*/}).isVisible())
  assert.match(await region.innerText(), /W\* → V\*.*V\*\* → W\*\*.*k\(f\(v\)\).*finite basis.*natural isomorphism.*equivalence/is)
  assert.doesNotMatch(await read(p),/1\/4/)
  await fits(p)
})

test('distinguish a backwards arrow, an obstruction, and a change of category', async t => {
  const p = await open(t,'#single')
  const section = p.getByRole('region',{ name:/one star/i })
  assert.ok((await section.boundingBox()).y < 100)
  assert.match(await section.innerText(), /finite.*real.*W\* → V\*.*φ.*all linear maps.*invertible/is)
  assert.match(await section.innerText(), /finite basis.*coordinate functionals.*basis.*V\*/is)
  await reveal(p,/^One star hint 1/)
  await reveal(p,/^One star hint 2/)
  assert.doesNotMatch(await read(p),/zero map|1\/4|k\(f\(v\)\)/)
  await reveal(p,/^Test the detour/)
  assert.match(await section.innerText(), /left inverse.*zero map.*\(f⁻¹\)\*.*4.*1/s)
  await fits(p)
})

test('bring a projection back to a dual map, no previous exercise assumed', async t => {
  const p = await open(t,'#rail',false)
  const section = p.getByRole('region',{ name:/projection/i })
  assert.ok((await section.boundingBox()).y < 100)
  assert.match(await section.innerText(), /real.*P.*⟨.*⟩.*P\*.*E/s)
  const note = field(p,/my projection/i)
  await note.fill('Does the other input move?')
  await excursion(p,/try the projection/i,/rail\.html#adjoint$/, /resume my projection/i, note)
  await reveal(p,/^Rail hint 1/)
  await reveal(p,/^Rail hint 2/)
  assert.doesNotMatch(await read(p),/1\/4|left inverse|k\(f\(v\)\)/)
  await reveal(p,/^Read the projection/)
  assert.match(await section.innerText(), /⟨Px, y⟩.*⟨x, Py⟩.*P\*\*.*⟨Px, y⟩/s)
  await follow(p,/revisit my reading/i)
  assert.ok(await field(p,/my reading/i).evaluate(el => document.activeElement === el))
  assert.equal(await note.inputValue(),'Does the other input move?')
  await fits(p)
})

test('inspect printed and reconstructed steps without losing a private attempt', async t => {
  const p = await open(t,'#square')
  const note = field(p,/my square/i)
  await note.fill('Does cancellation work at both ends?')
  await reveal(p,/^Square hint 1/)
  await reveal(p,/^Sources and evidence/)
  for (const [name, pattern] of [
    ['Smith 33.3', /footnote 2/], ['Equivalence definition', /Definition 127/],
    ['Ruler witness', /Arche\.Bidual\.workshops/], ['Square proof', /Arche\.Bidual\.square/],
    ['Equivalence proof', /Arche\.Bidual\.journey/], ['Single star solution', /Arche\.Bidual\.doubling/],
    ['Projection solution', /Arche\.Bidual\.projection/], ['Lean source', /theorem twoMatches/],
    ['Import test', /axioms Arche.Bidual.journey/], ['Proof guide', /M025\/S.p305-308/]
  ]) {
    const arriving = Promise.race([
      p.waitForEvent('popup').then(tab => ({ tab })),
      p.waitForEvent('download').then(download => ({ download }))
    ])
    await p.getByRole('link',{ name, exact:true }).press('Enter')
    const {tab,download} = await arriving
    if (tab) {
      assert.equal(await tab.evaluate(() => window.opener === null), true)
      assert.match(await tab.locator('body').innerText(),pattern)
      await tab.close()
    } else {
      let content = ''
      for await (const chunk of await download.createReadStream()) content += chunk
      assert.match(content,pattern)
    }
    assert.equal(await note.inputValue(),'Does cancellation work at both ends?')
  }
  await fits(p)
  await follow(p,/back to my square/i)
  assert.ok(await note.evaluate(el => document.activeElement === el))
  assert.match(await read(p),/supplies the input/)
  assert.doesNotMatch(await read(p),/1\/4|left inverse|k\(f\(v\)\)/)
})
