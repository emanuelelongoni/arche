const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, anchor = '', javaScriptEnabled = true, lesson = 'cancellation') {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({ javaScriptEnabled, offline: true,
    viewport: { width: 320, height: 720 } })
  context.setDefaultTimeout(3000)
  context.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  const page = await context.newPage()
  await page.goto(pathToFileURL('library/study/' + lesson + '.html').href + anchor)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const follow = (page, name) => page.getByRole('link', { name }).press('Enter')
const note = (page, name) => page.getByRole('textbox', { name })
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
const find = (page, term) => page.evaluate(t => window.find(t), term)

test('test both orders on a one-way filing rule before learning its name', async t => {
  const page = await open(t)
  assert.match(await read(page), /f ∘ g = f ∘ h.*g ∘ f = h ∘ f/s)
  assert.equal(await find(page, 'unbalanced'), false)
  const prediction = note(page, /filing/i)
  await prediction.fill('Who can arrive at D?')
  await reveal(page, /^Filing hint 1/)
  assert.equal(await find(page, 'unbalanced'), false)
  await reveal(page, /^Filing hint 2/)
  assert.doesNotMatch(await read(page), /unbalanced/)
  await reveal(page, /^Check the filing/)
  assert.match(await read(page), /only.*id.*only.*id.*S → D.*unbalanced/is)
  await fits(page)
  await follow(page, /resume my filing/i)
  assert.equal(await prediction.inputValue(), 'Who can arrive at D?')
  await reveal(page, /^Check the filing/)
  assert.equal(await find(page, 'unbalanced'), false)
})

for (const scripted of [true, false]) {
  test('compare Set with the filing category, including empty sets, scripts ' + scripted, async t => {
    const page = await open(t, '#sets', scripted)
    await page.getByRole('radio', { name: /know the arrow/i }).check()
    assert.doesNotMatch(await read(page), /Inserting a wait/)
    const attempt = note(page, /Set argument/i)
    await attempt.fill('Try an empty list of inputs.')
    assert.doesNotMatch(await read(page), /outside the image/)
    await reveal(page, /^Set hint 1/)
    await reveal(page, /^Set hint 2/)
    assert.doesNotMatch(await read(page), /unique preimage/)
    await reveal(page, /^Compare the Set/)
    assert.match(await read(page), /singleton.*outside the image.*unique preimage.*∅ → ∅/is)
    await follow(page, /test the endpoints/i)
    assert.match(page.url(), /#ends$/)
    await reveal(page, /^Endpoint hint 1/)
    await reveal(page, /^Endpoint hint 2/)
    await reveal(page, /^Check the endpoints/)
    assert.match(await read(page), /D is initial.*S is terminal.*empty function.*singleton/is)
    await fits(page)
    await follow(page, /resume my Set/i)
    assert.match(await attempt.inputValue(), /empty list/)
  })
}

for (const scripted of [true, false]) {
  test('change from integers to arbitrary arrows and return without losing work, scripts ' + scripted, async t => {
    const slips = await open(t, '', scripted, 'round-trips')
    const original = note(slips, /prediction/i)
    await original.fill('Do we need to recover the slip?')
    const [page] = await Promise.all([slips.waitForEvent('popup'), follow(slips, /cancel the reader/i)])
    await page.waitForLoadState()
    assert.match(page.url(), /#split$/)
    const practice = page.getByRole('region', {name: /one round trip/i})
    assert.match(await practice.innerText(), /p.*A → B.*s.*B → A.*p ∘ s.*split epi/is)
    assert.match(await practice.innerText(), /D → S/)
    const work = note(page, /split epi/i)
    await work.fill('Can s go after g?')
    await reveal(page, /^Split hint 1/)
    assert.doesNotMatch(await practice.innerText(), /∘ p\) ∘ s/)
    await reveal(page, /^Split hint 2/)
    assert.doesNotMatch(await practice.innerText(), /2n − n/)
    await reveal(page, /^Check my types/)
    assert.match(await practice.innerText(), /B → Z.*A → Z.*B → Z.*\(g ∘ p\) ∘ s.*\(h ∘ p\) ∘ s.*2n − n.*\(3, 6\)/s)
    await fits(page)
    const [again] = await Promise.all([page.waitForEvent('popup'), follow(page, /original integer/i)])
    await again.waitForLoadState()
    assert.match(again.url(), /round-trips.html#prediction$/)
    await again.close()
    await follow(page, /resume my split/i)
    assert.equal(await work.inputValue(), 'Can s go after g?')
    await page.close()
    assert.equal(await original.inputValue(), 'Do we need to recover the slip?')
  })
}

for (const scripted of [true, false]) {
  test('all four attempts and a hint survive evidence visits, scripts ' + scripted, async t => {
    const page = await open(t, '', scripted)
    const attempts = [/filing/i, /Set argument/i, /endpoint/i, /split epi/i]
    for (const name of attempts) await note(page, name).fill('Which direction?')
    await reveal(page, /^Split hint 1/)
    if (scripted) assert.equal(await find(page, 'Arche.Cancellation'), false)
    await reveal(page, /^Sources and evidence/)
    for (const [name, pattern] of [
      ['Two-status witness', /cat\.cancel\.balance\.witness/],
      ['Singleton test', /Arche\.Cancellation\.monoSet/],
      ['Colour test', /Arche\.Cancellation\.epiSet/],
      ['Set return', /Arche\.Cancellation\.balancedSet/],
      ['Empty cases', /Arche\.Cancellation\.emptyCases/],
      ['Endpoint proof', /Arche\.Cancellation\.endpointPractice/],
      ['Loop proof', /Arche\.Cancellation\.loop/],
      ['Slip solution', /Arche\.Cancellation\.slips/],
      ['Smith locators', /Definition 38/],
      ['Proof guide', /M016\/S.p084-087/],
      ['Lean source', /theorem filing/],
      ['Public import', /#check_failure g ≫ s/]
    ]) {
      // Different local file associations can display or download the evidence.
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
      for (const name of attempts) assert.equal(await note(page, name).inputValue(), 'Which direction?')
      assert.match(await read(page), /loop that does nothing/)
    }
    await fits(page)
    await follow(page, /resume the loop/i)
    assert.ok(await note(page, /split epi/i).evaluate(field => field === document.activeElement))
    assert.doesNotMatch(await read(page), /2n − n/)
  })
}

test('visit the identity triangles with the endpoint question still open', async t => {
  const page = await open(t, '#ends')
  const work = note(page, /endpoint/i)
  await work.fill('Check the candidate against itself.')
  const [triangles] = await Promise.all([page.waitForEvent('popup'), follow(page, /identity triangles/i)])
  await triangles.waitForLoadState()
  assert.match(triangles.url(), /opposite.html#dual$/)
  assert.match(await read(triangles), /adapter.*terminal/is)
  await triangles.close()
  assert.equal(await work.inputValue(), 'Check the candidate against itself.')
  assert.doesNotMatch(await read(page), /D is initial/)
})
