const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { execFileSync } = require('node:child_process')
const { chromium } = require('playwright')

execFileSync('python3', ['tools/function_reading.py'])
async function visit(t, anchor = '', javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 680 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(2500)
  await page.goto(pathToFileURL('build/study/functions.html').href + anchor)
  return page
}
const follow = (p, name) => p.getByRole('link', {name}).press('Enter')
const open = (p, name) => p.getByText(name).press('Enter')
const read = p => p.getByRole('main').innerText()
const find = (p, term) => p.evaluate(t => window.find(t), term)
const fits = async p => assert.ok(await p.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('from neighbourhoods, the compact set is supplied on only one trip', async t => {
  const p = await visit(t)
  await follow(p, /start with neighbourhoods/i)
  assert.match(p.url(), /#rectangle$/)
  const box = p.getByRole('textbox', {name: /two sides/i})
  await box.fill('Is a singleton enough?')
  assert.equal(await find(p, 'V × S(K, U)'), false)
  await open(p, /^Build the rectangle/)
  assert.match(await read(p), /x ∈ V ⊆ K ⊆ f⁻¹\(U\)/)
  await follow(p, /put the rectangle to work/i)
  assert.match(p.url(), /#transpose$/)
  await open(p, /^Take a log/)
  assert.match(await read(p), /Tube Lemma.*K × \{z\}/s)
  await open(p, /^Take a family/)
  assert.match(await read(p), /\(x, a\(z\)\)/)
  await fits(p)
  await follow(p, /resume my rectangle/i)
  assert.equal(await box.inputValue(), 'Is a singleton enough?')
  assert.ok(await box.evaluate(e => e === document.activeElement))
})

test('from the adjunction problem, turn the ordered pair around before bringing in topology', async t => {
  const p = await visit(t)
  await follow(p, /start with the adjunction/i)
  assert.match(p.url(), /#adjunction$/)
  const proposal = p.getByRole('textbox', {name: /correspondence/i})
  await proposal.fill('Try making a log for the identity.')
  assert.equal(await find(p, 'K(U(g)) = g'), false)
  await follow(p, /rehearse in sets/i)
  await p.getByRole('radio', {name: /know function/}).check()
  await open(p, /^Compare your rule/)
  assert.match(await read(p), /U\(K\(f\)\) = f.*K\(U\(g\)\) = g/s)
  assert.doesNotMatch(await read(p), /visitor’s card/)
  assert.match(await p.getByRole('img').getAttribute('aria-label'), /A × B.*K\(f\).*ev/)
  await follow(p, /try point first/i)
  await open(p, /^Check the order/)
  assert.match(await read(p), /L\(x, z\) = g\(z\)\(x\)/)
  await follow(p, /resume my correspondence/i)
  assert.equal(await proposal.inputValue(), 'Try making a log for the identity.')
  assert.ok(await proposal.evaluate(e => e === document.activeElement))
  await open(p, /^Check the decisive/)
  assert.match(await read(p), /X × H.*identity.*e\(x, f\) = f\(x\)/s)
  await follow(p, /test this reader on the line/i)
  assert.equal(await find(p, '2tx'), false)
  await open(p, /^Hint 1 · What gets held/)
  assert.equal(await find(p, '2tx'), false)
  await open(p, /^Hint 2 · Try this calibration/)
  assert.equal(await find(p, '2tx'), true)
  await open(p, /^Move both/)
  assert.match(await read(p), /\(f₀, 0\)/)
  await fits(p)
  await follow(p, /return to the family test/i)
  assert.match(p.url(), /#proposal$/)
})

for (const scripted of [true, false]) {
  test(`drop the local hypothesis at shrink, not at the tube, scripting ${scripted}`, async t => {
    const p = await visit(t, '#audit', scripted)
    const audit = p.getByRole('region', {name: /erase/i})
    const notes = audit.getByRole('textbox')
    await notes.fill('I still have a Hausdorff space.')
    await audit.getByRole('radio', {name: /Hausdorff alone/}).press('Space')
    assert.match(await audit.innerText(), /Shrink.*missing.*compact neighbourhood/is)
    await open(p, /^What about the opposite/)
    assert.match(await audit.innerText(), /Tube Lemma.*still/s)
    assert.doesNotMatch(await audit.innerText(), /shrink inside/i)
    await audit.getByRole('radio', {name: /locally compact and Hausdorff/i}).press('Space')
    assert.match(await audit.innerText(), /shrink inside.*f⁻¹\(U\)/is)
    assert.doesNotMatch(await audit.innerText(), /missing/i)
    assert.equal(await notes.inputValue(), 'I still have a Hausdorff space.')
    await fits(p)
  })
}

test('both entrances meet at two inverse equations and changes in both variables', async t => {
  const p = await visit(t)
  for (const [entrance, next] of [[/start with the adjunction/i, /compare the two changes/i],
                                 [/start with neighbourhoods/i, /assemble the adjunction/i]]) {
    await follow(p, entrance)
    await follow(p, next)
    assert.match(p.url(), /#together$/)
    const passage = p.getByRole('region', {name: /changing the dial/i})
    assert.match(await passage.innerText(), /u : W → Z.*v : Y → D/s)
    assert.equal(await find(p, 'v(g(x, u(w)))'), false)
    await open(p, /^Bridge hint 1/)
    await open(p, /^Bridge hint 2/)
    assert.equal(await find(p, 'v(g(x, u(w)))'), false)
    await open(p, /^Check the two trips/)
    assert.match(await passage.innerText(), /J\(T\(g\)\) = g.*T\(J\(a\)\) = a/s)
    assert.match(await passage.innerText(), /R\(v\).*v\(g\(x, u\(w\)\)\)/s)
    assert.match(await passage.innerText(), /CGWH.*k-ification/s)
    await fits(p)
    await open(p, /^Check the two trips/)
    await open(p, /^Bridge hint 1/)
    await open(p, /^Bridge hint 2/)
  }
})

for (const scripted of [true, false]) {
  test(`try the changed translation from a cold start and keep the original attempt, scripts ${scripted}`, async t => {
    const p = await visit(t, '#rewire', scripted)
    const practice = p.getByRole('region', {name: /new display/i})
    const notes = practice.getByRole('textbox')
    await notes.fill('I must change the second input first.')
    assert.match(await practice.innerText(), /x \+ t.*s².*−y.*x = s/s)
    if (scripted) assert.equal(await find(p, '−(s + s²)'), false)
    await open(p, /^Rewiring hint 1/)
    await open(p, /^Rewiring hint 2/)
    assert.doesNotMatch(await practice.innerText(), /−\(s \+ s²\)/)
    await follow(p, /practise with translations/i)
    await open(p, /^Compare the two readings/)
    assert.match(await read(p), /t \+ t = 2t/)
    await follow(p, /resume the display problem/i)
    assert.equal(await notes.inputValue(), 'I must change the second input first.')
    assert.ok(await notes.evaluate(e => e === document.activeElement))
    await open(p, /^Compare the two displays/)
    assert.match(await practice.innerText(), /−\(s \+ s²\)/)
    await fits(p)
  })
}

test('all local evidence and return destinations are available from the offline reading', async t => {
  const p = await visit(t)
  assert.equal(await find(p, 'Arche.FunctionSpace'), false)
  await open(p, /^Sources and evidence/)
  const { readFile } = await import('node:fs/promises')
  for (const [label, expected] of [
    ['Identity criterion', /top\.exponential\.identity/],
    ['Source map', /Definition 5\.1/],
    ['Proof guide', /M096\.q05/],
    ['Lean source', /theorem assembly/],
    ['Import checks', /fail_if_success/],
    ['Set comparison', /chartTrip/],
    ['Rectangle and tube', /theorem rectangle/]
  ]) {
    const link = p.getByRole('link', {name: label, exact: true})
    const href = await link.getAttribute('href')
    const body = await readFile(new URL(href, p.url()), 'utf8')
    assert.match(body, expected)
  }
  await fits(p)
  await p.evaluate(() => { for (const item of document.querySelectorAll('details')) item.open = true })
  assert.deepEqual(await p.evaluate(() => [...document.querySelectorAll('a[href^="#"]')]
    .filter(a => document.querySelectorAll(a.hash).length !== 1).map(a => a.hash)), [])
  await fits(p)
})

for (const scripted of [true, false]) {
  for (const direct of [true, false]) {
    test(`compare with Set without a rehearsal, ${direct ? 'cold' : 'from the rectangle'}, scripts ${scripted}`, async t => {
      const p = await visit(t, direct ? '#together' : '#rectangle', scripted)
      if (!direct) {
        await follow(p, /put the rectangle to work/i)
        await follow(p, /withdraw one assumption/i)
        await follow(p, /assemble the adjunction/i)
      }
      assert.match(p.url(), /#together$/)
      const passage = p.getByRole('region', {name: /changing the dial/i})
      const task = await passage.innerText()
      assert.match(task, /In Set.*all functions.*F : Z × X → Y.*F\(z, x\) = b\(z\)\(x\).*Which.*sets/is)
      assert.doesNotMatch(task, /J\(T\(g\)\) = g|v\(g\(x, u\(w\)\)\)/)
      await open(p, /^Check the two trips/)
      const answer = await passage.innerText()
      assert.match(answer, /F\(z, x\) = g\(x, z\).*J\(T\(g\)\) = g.*T\(J\(a\)\) = a/s)
      assert.doesNotMatch(answer, /the old calculation|the names|the beats|the signals/)
      await fits(p)
    })
  }
}

for (const scripted of [true, false]) {
  test(`return from either Set task to the same wiring attempt, scripts ${scripted}`, async t => {
    const p = await visit(t, '#together', scripted)
    const passage = p.getByRole('region', {name: /changing the dial/i})
    const notes = passage.getByRole('textbox')
    await notes.fill('Which variable selects my row?')
    await open(p, /^Bridge hint 1/)
    for (const [link, hash, returnLink, task] of [
      [/setting-first chart/i, '#cards', /back to my wiring from the chart/i, /your own rule/i],
      [/point-first logbook/i, '#point-first', /back to my wiring from the logbook/i, /your input order/i]
    ]) {
      const detour = passage.getByRole('link', {name: link})
      assert.equal(await detour.count(), 1)
      await detour.press('Enter')
      assert.equal(new URL(p.url()).hash, hash)
      await p.getByRole('textbox', {name: task}).fill('Keep z fixed.')
      await follow(p, returnLink)
      assert.equal(new URL(p.url()).hash, '#bridge')
      assert.ok(await notes.evaluate(e => e === document.activeElement))
      assert.equal(await notes.inputValue(), 'Which variable selects my row?')
      assert.match(await passage.innerText(), /What should the new row/)
      assert.doesNotMatch(await passage.innerText(), /J\(T\(g\)\) = g/)
      await fits(p)
    }
  })
}
