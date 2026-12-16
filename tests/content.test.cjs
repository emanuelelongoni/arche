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
  await page.goto(pathToFileURL('library/study/content.html').href + anchor)
  return page
}

const read = region => region.innerText()
const reveal = (region, name) => region.getByText(name).press('Enter')
const follow = (region, name) => region.getByRole('link', {name}).press('Enter')
const find = (page, term) => page.evaluate(t => window.find(t), term)
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

for (const scripts of [true, false]) {
  test('try the same line in both rings, return from fractions, scripts ' + scripts, async t => {
    const page = await open(t,'#line',scripts)
    const line = page.getByRole('region',{name:/line/i})
    assert.match(await read(line), /6X \+ 9.*ℤ\[X\].*ℚ\[X\].*unit.*irreducible.*prime.*primitive/is)
    const note = line.getByRole('textbox',{name:/verdict/})
    await note.fill('Does degree one settle both cases?')
    const [tab] = await Promise.all([page.waitForEvent('popup'), follow(line,/fractions/i)])
    await tab.waitForLoadState()
    assert.match(tab.url(), /forced-maps.html#fractions$/)
    await tab.close()
    await reveal(line,/^Line hint 1/)
    assert.doesNotMatch(await read(line), /3\(2X/)
    await reveal(line,/^Line hint 2/)
    assert.doesNotMatch(await read(line), /1\/3/)
    if (scripts) assert.equal(await find(page, '1/3'),false)
    await reveal(line,/^Compare/)
    assert.match(await read(line), /3\(2X \+ 3\).*3 − 2.*nonunits.*1\/3.*degrees.*prime.*primitive/is)
    await fits(page)
    await follow(line,/retry/i)
    assert.equal(await note.inputValue(), 'Does degree one settle both cases?')
  })
}

test('skip the glossary, then inspect the limit of transfer', async t => {
  const page = await open(t)
  const line = page.getByRole('region',{name:/line/i})
  await line.getByRole('radio',{name:/know the definitions/i}).check()
  assert.match(await read(line),/ℤ\[X\].*ℚ\[X\].*nonzero nonunit.*content 1/is)
  await reveal(line,/^Compare/)
  assert.match(await read(line),/6\.13.*2X \+ 3.*prime.*ℤ\[X\]/s)
  await follow(line,/product problem/i)
  assert.match(page.url(), /#product$/)
})

for (const scripts of [true,false]) {
  test('start at the product and visit the line with both attempts blank, scripts ' + scripts, async t => {
    const page = await open(t,'#product',scripts)
    const product = page.getByRole('region',{name:/extra factor/i})
    const verdict = page.getByRole('textbox',{name:/verdict/})
    const prediction = page.getByRole('textbox',{name:/prediction/})
    assert.equal(await verdict.inputValue(), '')
    assert.equal(await prediction.inputValue(), '')
    assert.doesNotMatch(await read(product), /your first verdict|you have found a common factor/i)
    await follow(product,/6X \+ 9.*ℤ\[X\].*ℚ\[X\]/)
    assert.match(page.url(), /#line$/)
    assert.equal(await verdict.inputValue(), '')
    assert.equal(await prediction.inputValue(), '')
    await fits(page)
  })

  test('work out the content from a cold product entry, scripts ' + scripts, async t => {
    const page = await open(t,'#product',scripts)
    const product = page.getByRole('region',{name:/extra factor/i})
    const note = product.getByRole('textbox',{name:/prediction/})
    assert.match(await read(product), /ℤ\[X\].*content.*primitive.*6X \+ 9.*6X \+ 4.*Gauss/is)
    await note.fill('Do the middle terms cause trouble?')
    assert.doesNotMatch(await read(product), /78|2X \+ 3|3X \+ 2/)
    await reveal(product,/^Product hint 1/)
    await reveal(product,/^Product hint 2/)
    if (scripts) assert.equal(await find(page, '78X'),false)
    await reveal(product,/^Check the product/)
    assert.match(await read(product), /2X \+ 3.*3X \+ 2.*primitive.*Gauss.*content.*6.*36X² \+ 78X \+ 36/is)
    await reveal(product,/^Why can/)
    assert.match(await read(product), /prime.*modulo.*product.*domain.*zero.*primitive/is)
    await fits(page)
    await follow(product,/6X \+ 9.*ℤ\[X\].*ℚ\[X\]/)
    assert.match(page.url(), /#line$/)
    assert.equal(await note.inputValue(), 'Do the middle terms cause trouble?')
    if (scripts) assert.equal(await find(page, '1/3'),false)
  })
}

test('offline evidence identifies the proof, both tasks, transfer witness and source slips', async t => {
  const page = await open(t,'#product',false)
  const { readFile } = require('node:fs/promises')
  const note = page.getByRole('textbox',{name:/prediction/})
  await note.fill('Test divisibility at both ends')
  await reveal(page, /^Sources and checks/)
  for (const [name, pattern] of [
    ['Roman 5', /Theorem 5\.6/],
    ['Roman 6', /Theorem 6\.13/],
    ['Line solution', /Arche\.RingContent\.lineCheck/],
    ['Degree proof', /Arche\.RingContent\.linear/],
    ['Failed inference', /refutes: ring\.content\.naive/],
    ['Product solution', /Arche\.RingContent\.productCheck/],
    ['Reduction proof', /Arche\.RingContent\.gauss/],
    ['Lean source', /theorem vanishes/],
    ['Import checks', /import Arche/],
    ['Proof guide', /R\.x6\.2.*417\.3.*R\.x6\.17.*172\.8/s]
  ]) {
    const link = page.getByRole('link',{name,exact:true})
    assert.equal(await link.getAttribute('target'), '_blank')
    assert.match(await link.getAttribute('rel'), /noopener/)
    assert.match(await readFile(new URL(await link.getAttribute('href'), page.url()),'utf8'),pattern)
  }
  const [tab] = await Promise.all([page.waitForEvent('popup'), follow(page,/Roman 6/)])
  await tab.waitForLoadState()
  assert.match(tab.url(), /R\.p155-158\.gauss\.json$/)
  await tab.close()
  assert.equal(await note.inputValue(), 'Test divisibility at both ends')
  await fits(page)
})
