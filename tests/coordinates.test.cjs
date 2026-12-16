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
  await page.goto(pathToFileURL('library/study/coordinates.html').href + anchor)
  return page
}
const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const follow = (page, name) => page.getByRole('link', { name }).press('Enter')
const note = (page, name) => page.getByRole('textbox', { name })
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
const find = (page, term) => page.evaluate(t => window.find(t), term)

test('test the extra fader before comparing the two desks', async t => {
  const page = await open(t)
  assert.match(await read(page), /\(1, 0\).*\(0, 1\).*\(1, 1\).*\(1, −1\).*\(8, 2\)/s)
  const work = note(page, /mix/i)
  await work.fill('Can one knob undo two?')
  assert.equal(await find(page, '(5, 3)'), false)
  await reveal(page, /^Mixer hint 1/)
  assert.equal(await find(page, '(5, 3)'), false)
  await reveal(page, /^Mixer hint 2/)
  assert.equal(await find(page, '2L − M − D'), false)
  await reveal(page, /^Compare the desks/)
  assert.match(await read(page), /\(a \+ b, a − b\).*\(x \+ y\)\/2.*\(5, 3\).*2L − M − D.*\(0, 0\)/s)
  await fits(page)
  await follow(page, /resume my mix/i)
  assert.equal(await work.inputValue(), 'Can one knob undo two?')
  await reveal(page, /^Compare the desks/)
  assert.equal(await find(page, '(5, 3)'), false)
})

for (const scripted of [true, false]) {
  test('read the general test without the studio and locate the choice step, scripts ' + scripted, async t => {
    const page = await open(t, '#test', scripted)
    await page.getByRole('radio', { name: /know vector addition/i }).check()
    assert.doesNotMatch(await read(page), /Freeze the recording/)
    assert.match(await read(page), /field K.*finite support.*independent.*basis/s)
    const work = note(page, /coefficient/i)
    await work.fill('Subtract. Can the support be infinite?')
    await reveal(page, /^Coefficient hint 1/)
    await reveal(page, /^Coefficient hint 2/)
    assert.doesNotMatch(await read(page), /Zorn/)
    await reveal(page, /^Check both directions/)
    assert.match(await read(page), /union.*c − d.*zero.*zero family/is)
    await reveal(page, /^Where does choice/)
    assert.match(await read(page), /nonempty chain.*union.*Zorn.*maximal.*outside.*span/s)
    await fits(page)
    await follow(page, /resume my coefficient/i)
    assert.equal(await work.inputValue(), 'Subtract. Can the support be infinite?')
  })
}

for (const scripted of [true, false]) {
  test('try a track with infinitely many positions, then resume after the survey, scripts ' + scripted, async t => {
    const page = await open(t, '#track', scripted)
    const track = page.getByRole('region', {name: /infinite/i})
    assert.match(await track.innerText(), /ℕ.*ℚ.*one.*zero.*independent.*which.*1, 1, 1/is)
    const work = note(page, /track/i)
    await work.fill('Check one position.')
    await reveal(page, /^Track hint 1/)
    await reveal(page, /^Track hint 2/)
    assert.doesNotMatch(await track.innerText(), /outside the support/)
    await reveal(page, /^Check the track/)
    assert.match(await track.innerText(), /cₖ.*independent.*finite support.*outside the support/s)
    await fits(page)
    const [other] = await Promise.all([page.waitForEvent('popup'), follow(page, /hillside survey/i)])
    await other.waitForLoadState()
    assert.match(other.url(), /basis-extension\.html#survey$/)
    assert.match(await read(other), /T\(d\) = 6/)
    await other.close()
    await follow(page, /resume my track/i)
    assert.equal(await work.inputValue(), 'Check one position.')
    await reveal(page, /^Check the label/)
    assert.match(await read(page), /\(5, 3\).*\(8, 2\).*order/s)
    await follow(page, /retry the desks/i)
    assert.match(page.url(), /#desks$/)
  })
}

for (const scripted of [true, false]) {
  test('trace the desk, support and choice arguments without losing the label, scripts ' + scripted, async t => {
    const page = await open(t, '#return', scripted)
    const slip = note(page, /loose label/i)
    await slip.fill('I need the desk name.')
    await reveal(page, /^Label hint 1/)
    await reveal(page, /^Label hint 2/)
    if (scripted) assert.equal(await find(page, 'Arche.Coordinates'), false)
    await reveal(page, /^Sources and evidence/)
    for (const [name, pattern] of [
      ['Desk witness', /Arche\.Coordinates\.spareWitness/],
      ['Two bases', /Arche\.Coordinates\.bothBases/],
      ['Coefficient proof', /Arche\.Coordinates\.settings/],
      ['Chain proof', /Arche\.Coordinates\.gather/],
      ['Choice proof', /Arche\.Coordinates\.between/],
      ['Track solution', /Arche\.Coordinates\.track/],
      ['Label solution', /Arche\.Coordinates\.labelsMatter/],
      ['Roman’s tests', /Theorem 1\.67/],
      ['Proof guide', /M029\/L.p073-076/],
      ['Lean source', /theorem spareWitness/],
      ['Import test', /#print axioms Arche.Coordinates.track/]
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
    await follow(page, /back to my slip/i)
    assert.equal(await slip.inputValue(), 'I need the desk name.')
    assert.doesNotMatch(await read(page), /The slip alone/)
  })
}

for (const scripted of [true, false]) {
  test('use Roman I B.9 to read an upper bound and return to the chain, scripts ' + scripted, async t => {
    const page = await open(t, '#test', scripted)
    const proof = note(page, /coefficient/i)
    await proof.fill('When does the union stay independent?')
    await reveal(page, /^Where does choice/)
    const [order] = await Promise.all([page.waitForEvent('popup'), follow(page, /four bags/i)])
    await order.waitForLoadState()
    assert.match(order.url(), /order-return\.html/)
    assert.match(await read(order), /bags.*inclusion/is)
    await order.close()
    await follow(page, /resume the chain/i)
    assert.match(page.url(), /#chain$/)
    assert.match(await read(page), /nonempty chain.*upper bounds/s)
    assert.equal(await proof.inputValue(), 'When does the union stay independent?')
    assert.doesNotMatch(await read(page), /2L − M − D/)
    await fits(page)
  })
}

test('identify both bases and the failed independence test on a direct visit', async t => {
  const page = await open(t, '#test')
  await page.getByRole('radio', { name: /know vector addition/i }).check()
  await reveal(page, /^After the mixer/)
  assert.match(await read(page), /\(L, R\).*\(M, D\).*bases.*\(L, M, D\).*independent/s)
  assert.doesNotMatch(await read(page), /Zorn/)
  await follow(page, /try the desk calculation/i)
  assert.match(page.url(), /#desks$/)
  await fits(page)
})
