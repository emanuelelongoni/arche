const { test } = require('node:test')
const assert = require('node:assert/strict')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function visit(t, anchor, javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({ offline: true, javaScriptEnabled,
    viewport: { width: 320, height: 700 } })
  context.setDefaultTimeout(3000)
  context.on('request', req => assert.equal(new URL(req.url()).protocol, 'file:'))
  const p = await context.newPage()
  await p.goto(pathToFileURL('library/study/channels.html').href + '#' + anchor)
  return p
}
const region = (page, name) => page.getByRole('region', { name })
const reveal = (part, title) => part.getByText(title).press('Enter')
const follow = (part, name) => part.getByRole('link', {name}).press('Enter')
const narrow = async p => assert.ok(await p.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('infer the lengths without seeing the wires or losing the first guess', async t => {
  const p = await visit(t, 'report')
  const r = region(p, /sealed/i)
  assert.match(await r.innerText(), /seven.*channel.*zero.*3, 5, 6, 7.*length/is)
  const note = r.getByRole('textbox')
  await note.fill('Do 3, 3 and 1 work?')
  assert.equal(await p.evaluate(() => window.find('4, 2 and 1')), false)
  await reveal(r, /^Report hint 1/)
  assert.doesNotMatch(await r.innerText(), /4, 2 and 1|3, 2, 1, 1/)
  await reveal(r, /^Report hint 2/)
  await reveal(r, /^Open the report/)
  assert.match(await r.innerText(), /min.*3, 2, 1, 1.*4, 2 and 1/is)
  assert.match(await r.getByRole('img').getAttribute('aria-label'), /four.*two.*one/i)
  await follow(r, /resume my lengths/i)
  assert.equal(await note.inputValue(), 'Do 3, 3 and 1 work?')
  assert.ok(await note.evaluate(n => n === document.activeElement))
  await narrow(p)
})

test('skip the introduction and visit coordinates without losing the reading', async t => {
  const p = await visit(t, 'report', false)
  const r = region(p, /sealed/i)
  await r.getByRole('radio', { name: /know kernels/ }).check()
  assert.match(await r.innerText(), /dₖ = dim ker Nᵏ/)
  assert.doesNotMatch(await r.innerText(), /We count independent/)
  const note = r.getByRole('textbox')
  await note.fill('What if the recorder has no wires?')
  const [basis] = await Promise.all([p.waitForEvent('popup'), follow(r, /mixing desks/i)])
  await basis.waitForLoadState()
  assert.match(basis.url(), /coordinates.html#desks$/)
  assert.equal(await basis.evaluate(() => window.opener === null), true)
  await basis.close()
  await follow(r, /resume my lengths/i)
  assert.equal(await note.inputValue(), 'What if the recorder has no wires?')
  await reveal(r, /^Open the report/)
  assert.match(await r.innerText(), /4, 2 and 1/)
  await narrow(p)
})

for (const scripts of [true, false]) {
  test('compare two reports with the same first reading, scripts ' + scripts, async t => {
    const p = await visit(t, 'pair', scripts)
    const r = region(p, /same label/i)
    assert.match(await r.innerText(), /complex.*3.*1.*2.*2.*characteristic.*kernel/is)
    await reveal(r, /^Pair hint 1/)
    assert.doesNotMatch(await r.innerText(), /3 versus 4/)
    await reveal(r, /^Pair hint 2/)
    await reveal(r, /^Check the labels/)
    assert.match(await r.innerText(), /A³.*B².*t⁴.*2.*3 versus 4/is)
    await narrow(p)
  })
}

test('test splitting and normality independently before returning to the recorder', async t => {
  const p = await visit(t, 'normal')
  const r = region(p, /normal/i)
  assert.match(await r.innerText(), /complex.*seven.*T⁴ = 0.*3.*normal.*adjoint.*split/is)
  await reveal(r, /^Normal hint 1/)
  assert.doesNotMatch(await r.innerText(), /T = 0|z⁴ = 0/)
  await reveal(r, /^Normal hint 2/)
  await reveal(r, /^Check splitting/)
  assert.match(await r.innerText(), /divides.*t⁴.*linear.*Jordan/is)
  await reveal(r, /^Test the certificate/)
  assert.match(await r.innerText(), /orthonormal.*z⁴.*T = 0.*7.*3/is)
  await reveal(r, /^Why does/)
  assert.match(await r.innerText(), /w =.*orthogonal.*complement.*eigenvalue.*orthonormal/is)
  await follow(r, /return to the sealed/i)
  assert.match(p.url(), /#report$/)
  await narrow(p)
})

test('catch a mismatch at the first positive size and read the changed indices', async t => {
  const p = await visit(t, 'report')
  const r = region(p, /sealed/i)
  assert.doesNotMatch(await r.innerText(), /bₖ|3 − 2/)
  await reveal(r, /^Read the printed notation/)
  assert.match(await r.innerText(), /372.*less than.*3 − 2.*exactly.*373.*−N/is)
  await narrow(p)
})

for (const scripts of [true, false]) {
  test('read the evidence with Enter without replacing the open calculation, scripts ' + scripts, async t => {
    const p = await visit(t, '', scripts)
    await follow(p, /^Normality test$/)
    const r = region(p, /normal/i)
    const note = r.getByRole('textbox')
    await note.fill('What happens on the orthogonal complement?')
    await reveal(r, /^Normal hint 1/)
    await reveal(p, /^Sources and evidence/)
    const original = p.url()
    for (const [name, expected] of [
      ['Theorem 9.68', /Theorem 9\.68/], ['Theorem 8.11', /Theorem 8\.11/],
      ['kernel proof', /proves: lin\.channels\.count/],
      ['strict bound', /refutes: lin\.channels\.literal/],
      ['same labels', /refutes: lin\.channels\.label/],
      ['eigenbasis proof', /proves: lin\.channels\.spectral/],
      ['Lean source', /theorem twiceMiddle/], ['public imports', /import Arche/],
      ['proof guide', /M034\/L\.p370-373/]
    ]) {
      const link = p.getByRole('link', {name, exact: true})
      assert.equal(await link.getAttribute('target'), '_blank')
      assert.equal(await link.getAttribute('rel'), 'noopener')
      const [visit] = await Promise.all([
        Promise.race([
          p.waitForEvent('popup').then(tab => ({tab})),
          p.waitForEvent('download').then(file => ({file})),
          p.waitForEvent('framenavigated').then(() => assert.fail('lesson replaced'))
        ]),
        link.press('Enter')
      ])
      if (visit.tab) {
        assert.equal(await visit.tab.evaluate(() => window.opener === null), true)
        assert.match(await visit.tab.locator('body').innerText(), expected)
        await visit.tab.close()
      } else {
        const { readFile } = require('node:fs/promises')
        assert.match(await readFile(await visit.file.path(), 'utf8'), expected)
      }
      assert.equal(p.url(), original)
      assert.equal(await note.inputValue(), 'What happens on the orthogonal complement?')
      assert.match(await r.innerText(), /which polynomial/i)
      assert.doesNotMatch(await r.innerText(), /T = 0/)
    }
    await follow(r, /resume my verdict/i)
    assert.ok(await note.evaluate(n => n === document.activeElement))
    await narrow(p)
  })
}
