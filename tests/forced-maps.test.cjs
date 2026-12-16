const { test } = require('node:test')
const assert = require('node:assert/strict')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, anchor = '', scripts = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({ offline: true, javaScriptEnabled: scripts,
    viewport: { width: 320, height: 720 } })
  context.setDefaultTimeout(3000)
  context.on('request', req => assert.equal(new URL(req.url()).protocol, 'file:'))
  const page = await context.newPage()
  await page.goto(pathToFileURL('library/study/forced-maps.html').href + anchor)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const follow = (page, name) => page.getByRole('link', {name}).press('Enter')
const find = (page, term) => page.evaluate(t => window.find(t), term)
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('try reducing a half before asking what happens to a third', async t => {
  const page = await open(t)
  const note = page.getByRole('textbox', { name: /half/ })
  await note.fill('I will cancel first.')
  assert.match(await read(page), /1\/2.*3\/6.*1\/3/s)
  assert.equal(await find(page, '2·2'), false)
  await reveal(page, /^First hint/)
  assert.equal(await find(page, '2·2'), false)
  await reveal(page, /^Second hint/)
  assert.doesNotMatch(await read(page), /0·x = 1/)
  await reveal(page, /^Check the half/)
  assert.match(await read(page), /2·2.*0·x = 0.*0·x = 1/s)
  await fits(page)
  await follow(page, /retry the half/i)
  assert.equal(await note.inputValue(), 'I will cancel first.')
})
for (const scripts of [true, false]) {
  test('return from sets to the unital ring map and check the printed kernel, scripts ' + scripts, async t => {
    const page = await open(t, '#classes', scripts)
    await page.getByRole('radio', {name: /know ideals/}).check()
    const exercise = page.getByRole('region', {name: /less information/i})
    assert.match(await exercise.innerText(), /two-sided.*g.*R\/I.*ker.*injective/is)
    const note = page.getByRole('textbox', {name: /class test/})
    await note.fill('Do I need all of the kernel?')
    const [tab] = await Promise.all([page.waitForEvent('popup'), follow(page, /set triangle/i)])
    await tab.waitForLoadState()
    assert.match(tab.url(), /set-quotients.html#comparison$/)
    await tab.close()
    await reveal(page, /^Class hint 1/)
    await reveal(page, /^Class hint 2/)
    assert.doesNotMatch(await exercise.innerText(), /f\(r − s\)/)
    await reveal(page, /^Build the map/)
    assert.match(await exercise.innerText(), /f\(r − s\).*g\(\[rs\]\).*surjective.*injective.*range/is)
    await reveal(page, /^Check Roman/)
    assert.match(await exercise.innerText(), /75.*identity.*zero/is)
    await fits(page)
    await follow(page, /retry the class test/i)
    assert.equal(await note.inputValue(), 'Do I need all of the kernel?')
  })
}
test('recover the field map without assuming the domain map embeds', async t => {
  const page = await open(t,'#fractions')
  const exercise = page.getByRole('region', {name: /more inputs/i})
  const note = page.getByRole('textbox',{name:/denominator/})
  await note.fill('Does preserving 1 suffice?')
  assert.match(await exercise.innerText(), /domain.*field.*injective.*1/is)
  await reveal(page, /^Fraction hint 1/)
  await reveal(page, /^Fraction hint 2/)
  assert.equal(await find(page, 'f(ad)'), false)
  await reveal(page, /^Extend the map/)
  assert.match(await exercise.innerText(), /f\(b\).*injective.*f\(ad\).*f\(bd\).*f\(ac\).*unique.*injective/is)
  await fits(page)
  await follow(page, /retry the denominator/i)
  assert.equal(await note.inputValue(), 'Does preserving 1 suffice?')
})
test('distinguish a bad spelling from a rational without any good spelling', async t => {
  const page = await open(t,'#return')
  const note = page.getByRole('textbox',{name:/prime/})
  await note.fill('Can I choose another name for 1/p?')
  const practice = page.getByRole('region',{name:/another prime/i})
  assert.match(await practice.innerText(), /2p.*p \+ 1.*1\/p.*p\/p/s)
  await reveal(page, /^Prime hint 1/)
  await reveal(page, /^Prime hint 2/)
  assert.equal(await find(page, 'b = ap'), false)
  await reveal(page, /^Compare the two demands/)
  assert.match(await practice.innerText(), /2p.*1.*injective.*cross.*b = ap.*p\/p.*0.*1/is)
  await fits(page)
  await follow(page, /back to the half/i)
  assert.match(page.url(), /#half$/)
  assert.equal(await note.inputValue(), 'Can I choose another name for 1/p?')
  assert.equal(await find(page, '2·2'), false)
})
test('offline reading links the exact correction, fraction route and prime checks', async t => {
  const page = await open(t,'#return',false)
  const { readFile } = require('node:fs/promises')
  await reveal(page, /^Sources and checks/)
  for (const [name, pattern] of [
    ['Roman 3', /R\.p073-076\.fibre/],
    ['Roman 4', /Theorem 4\.36/],
    ['Kernel correction', /refutes: ring\.forced\.fibre/],
    ['Class proof', /Arche\.ForcedMaps\.descent/],
    ['Fraction proof', /Arche\.ForcedMaps\.extensionTest/],
    ['Prime witness', /Arche\.ForcedMaps\.lostPrime/],
    ['Prime solution', /Arche\.ForcedMaps\.goodNames/],
    ['Lean source', /theorem printedFibre/],
    ['Import checks', /import Arche/],
    ['Proof guide', /R\.x4\.18/]
  ]) {
    const link = page.getByRole('link', {name,exact:true})
    assert.match(await readFile(new URL(await link.getAttribute('href'), page.url()), 'utf8'),pattern)
  }
  await fits(page)
})
