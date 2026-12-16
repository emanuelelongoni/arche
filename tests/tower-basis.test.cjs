const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, anchor = '', javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({ javaScriptEnabled, offline: true,
    viewport: { width: 320, height: 680 } })
  context.setDefaultTimeout(2500)
  context.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  const page = await context.newPage()
  await page.goto(pathToFileURL('library/study/tower-basis.html').href + anchor)
  return page
}
const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const follow = (page, name) => page.getByRole('link', { name }).press('Enter')
const note = (page, name) => page.getByRole('textbox', { name })
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
const find = (page, term) => page.evaluate(t => window.find(t), term)

test('recover the six coefficients, keeping both proofs hidden until requested', async t => {
  const page = await open(t)
  assert.match(await read(page), /F ⊆ K ⊆ E.*\(1, u\).*\(1, v, w\).*1 − u.*independence.*spanning.*elements/is)
  const draft = page.getByText('Draft', { exact: true })
  assert.equal(await draft.evaluate(tag => {
    const range = document.createRange()
    range.selectNodeContents(tag)
    return range.getClientRects().length
  }), 1, 'draft status fits on one line')
  const work = note(page, /message/i)
  await work.fill('Can two entries cancel?')
  for (const prompt of [/^Message hint 1/, /^Message hint 2/]) {
    await reveal(page, prompt)
    assert.equal(await find(page, '(1, 1, 1, −1, 0, 1)'), false)
  }
  await reveal(page, /^Read the message/)
  assert.match(await read(page), /\(1, u, v, uv, w, uw\).*\(1, 1, 1, −1, 0, 1\).*rows.*zero.*zero.*span.*q⁶.*64/is)
  await fits(page)
  await follow(page, /resume my message/i)
  assert.equal(await work.inputValue(), 'Can two entries cancel?')
  await reveal(page, /^Read the message/)
  assert.equal(await find(page, '(1, 1, 1, −1, 0, 1)'), false)
})

for (const scripted of [true, false]) {
  test('try a new field size and bring the finite tower comparison back, scripts ' + scripted, async t => {
    const page = await open(t, '#relay', scripted)
    await page.getByRole('radio', { name: /know bases/i }).check()
    assert.doesNotMatch(await read(page), /ordinary field arithmetic/)
    assert.doesNotMatch(await read(page), /divides|[∣∤]/)
    const work = note(page, /relay/i)
    await work.fill('Eight sounds small enough.')
    await reveal(page, /^Relay hint 1/)
    await reveal(page, /^Relay hint 2/)
    assert.doesNotMatch(await read(page), /3 ∤ 8/)
    await reveal(page, /^Check the relay/)
    assert.match(await read(page), /\[K : F\].*divides.*2³.*3 ∤ 8.*2⁸.*256/s)
    const [other] = await Promise.all([page.waitForEvent('popup'), follow(page, /growing tower/i)])
    await other.waitForLoadState()
    assert.match(other.url(), /finite-towers\.html$/)
    assert.match(await read(other), /11\.19/)
    await other.close()
    await follow(page, /resume my relay/i)
    assert.equal(await work.inputValue(), 'Eight sounds small enough.')
    assert.doesNotMatch(await read(page), /\(1, 1, 1, −1, 0, 1\)/)
    await fits(page)
  })
}

for (const scripted of [true, false]) {
  test('compare the proposed intermediate fields and return to weights, scripts ' + scripted, async t => {
    const page = await open(t, '#return', scripted)
    assert.doesNotMatch(await read(page), /divides|[∣∤]/)
    await reveal(page, /^Open the proposal/)
    const work = note(page, /proposal/i)
    await work.fill('The two numbers agree. Is the field fixed?')
    assert.match(await read(page), /ℚ\(i\).*ℚ\(√2\).*ℂ/s)
    await reveal(page, /^Proposal hint 1/)
    assert.doesNotMatch(await read(page), /minimal polynomial/)
    await reveal(page, /^Proposal hint 2/)
    assert.match(await read(page), /monic.*leading coefficient.*1.*minimal polynomial.*least degree/is)
    assert.doesNotMatch(await read(page), /2 ∣ 2/)
    await reveal(page, /^Compare the fields/)
    assert.match(await read(page), /2 ∣ 2.*imaginary part.*one.*particular/is)
    await fits(page)
    await follow(page, /resume my proposal/i)
    assert.equal(await work.inputValue(), 'The two numbers agree. Is the field fixed?')
    const [other] = await Promise.all([page.waitForEvent('popup'), follow(page, /coefficient test/i)])
    await other.waitForLoadState()
    assert.match(other.url(), /coordinates\.html#test$/)
    assert.match(await read(other), /basis.*independent|independent.*basis/is)
    await other.close()
    await follow(page, /back to the message/i)
    assert.match(page.url(), /#message$/)
    assert.doesNotMatch(await read(page), /\(1, 1, 1, −1, 0, 1\)/)
  })
}

for (const scripted of [true, false]) {
  test('inspect the proofs without opening an answer or losing the question, scripts ' + scripted, async t => {
    const page = await open(t, '#message', scripted)
    const work = note(page, /message/i)
    await work.fill('Whose scalars?')
    if (scripted) assert.equal(await find(page, 'Arche.TowerBasis'), false)
    await reveal(page, /^Sources and evidence/)
    for (const [name, pattern] of [
      ['Regroup', /Arche\.TowerBasis\.regroup/],
      ['Independence', /Arche\.TowerBasis\.testZero/],
      ['Spanning', /Arche\.TowerBasis\.spanning/],
      ['Product basis', /Arche\.TowerBasis\.product/],
      ['Degree', /Arche\.TowerBasis\.degrees/],
      ['Cardinality', /Arche\.TowerBasis\.countMessages/],
      ['Message solution', /Arche\.TowerBasis\.message/],
      ['Inclusion test', /Arche\.TowerBasis\.obstruction/],
      ['Relay solution', /Arche\.TowerBasis\.relay/],
      ['Quadratic degree', /Arche\.TowerBasis\.quadratic/],
      ['Witness', /Arche\.TowerBasis\.proposal/],
      ['Source map', /Theorem 1\.11/],
      ['Proof guide', /M042\/F.p017-020/],
      ['Lean source', /theorem testZero/],
      ['Import test', /#print axioms Arche.TowerBasis.proposal/]
    ]) {
      const arrival = Promise.race([
        page.waitForEvent('popup').then(tab => ({ tab })),
        page.waitForEvent('download').then(download => ({ download }))
      ])
      await page.getByRole('link', {name, exact: true}).press('Enter')
      const { tab, download } = await arrival
      if (tab) {
        assert.equal(await tab.evaluate(() => window.opener === null), true)
        assert.match(await tab.locator('body').innerText(), pattern)
        await tab.close()
      } else {
        let body = ''
        for await (const chunk of await download.createReadStream()) body += chunk
        assert.match(body, pattern)
      }
    }
    await fits(page)
    await follow(page, /back to my weights/i)
    assert.equal(await work.inputValue(), 'Whose scalars?')
    assert.doesNotMatch(await read(page), /\(1, 1, 1, −1, 0, 1\)/)
  })
}

test('enter with known bases and compare fields without opening a hint or the first worked example', async t => {
  const page = await open(t)
  await page.setViewportSize({ width: 1120, height: 760 })
  await page.getByRole('radio', { name: /know bases/i }).check()
  await follow(page, /try complex numbers/i)
  await reveal(page, /^Open the proposal/)
  await reveal(page, /^Compare the fields/)
  assert.match(await read(page), /minimal polynomial.*quadratic|simple extension theorem.*ℚ.*2 ∣ 2/s)
  assert.doesNotMatch(await read(page), /\(1, 1, 1, −1, 0, 1\)/)
  await follow(page, /translate the message/i)
  await reveal(page, /^Read the message/)
  assert.match(await read(page), /βⱼ.*over K|over K.*βⱼ/s)
  await fits(page)
})

test('choose a continuation and return to the same relay test without an answer', async t => {
  const page = await open(t, '#relay')
  const work = note(page, /relay/i)
  await work.fill('Which degree would I try first?')
  await reveal(page, /^More than one relay/)
  for (const [label, target] of [
    [/sheets/i, /colou?r.*divisor/is],
    [/Frobenius/i, /automorphism.*σ³ = φ/is]
  ]) {
    const [next] = await Promise.all([page.waitForEvent('popup'), follow(page, label)])
    await next.waitForLoadState()
    assert.match(await read(next), target)
    await next.close()
    await follow(page, /return to my test/i)
    assert.equal(await work.inputValue(), 'Which degree would I try first?')
    assert.doesNotMatch(await read(page), /3 ∤ 8|2 ∣ 2/)
  }
})
