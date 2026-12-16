const assert = require('node:assert/strict')
const { readFileSync, readdirSync } = require('node:fs')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

const study = 'library/study/'
const index = pathToFileURL(study + 'index.html').href
const readings = readdirSync(study).filter(f =>
  f.endsWith('.html') && !f.endsWith('.template.html') && f !== 'index.html'
)

async function enter(t, width, javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ offline: true, javaScriptEnabled, viewport: { width, height: 800 } })
  page.setDefaultTimeout(4000)
  await page.goto(index)
  return page
}

test('browse every standalone reading offline, even without scripts', async t => {
  const page = await enter(t, 320, false)
  const links = await page.getByRole('region', {name: /find/i})
    .getByRole('link').evaluateAll(all => all.map(a => a.href))
  const destinations = new Set(links.map(link => link.split(/[?#]/)[0]))
  destinations.delete(index)
  assert.deepEqual(destinations, new Set(readings.map(file => pathToFileURL(study + file).href)))
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
})

test('every destination, even inside a disclosure, exists and opens at a visible place', async t => {
  const page = await enter(t, 1180)
  const links = await page.evaluate(() => [...new Set(Array.from(document.links, a => a.href))])
  const allowed = new Set([index, ...readings.map(file => pathToFileURL(study + file).href)])
  for (const task of ['L.xB.9', 'R.xB.9', 'F.xA.9', 'F.x5.13']) {
    allowed.add(new URL('order-return.html?practice=' + task, index).href)
  }
  for (const link of links) {
    const [url, id] = link.split('#')
    assert.ok(allowed.has(url), link)
    if (id) {
      await page.goto(link)
      assert.ok(await page.locator('#' + id).isVisible(), link)
    }
  }
})

async function results(page, query) {
  await page.getByRole('searchbox').fill(query)
  return page.getByRole('region', {name: /find/i}).getByRole('link').evaluateAll(all => [...new Set(all
    .map(a => a.pathname.split('/').pop()).filter(f => f !== 'index.html'))])
}

test('match each exercise only in the edition where it occurs', async t => {
  const page = await enter(t, 1180)
  for (const id of ['L.xB.9', 'R.xB.9', 'F.xA.9', 'F.x5.13', 'Roman I B.9', 'Roman III B.9',
    'Roman IV A.9', 'Roman IV 5.13']) {
    assert.deepEqual(await results(page, id), ['order-return.html'], id)
  }
  for (const id of ['B 5.13', 'Roman III 5.13', 'Roman IV B.9', 'R.xA.9', 'L.x5.13', 'R.x7.23']) {
    assert.deepEqual(await results(page, id), [], id)
  }
})

test('open the selected exercise instead of the default on a shared reading', async t => {
  const page = await enter(t, 320)
  for (const [id, label] of [['L.xB.9', 'Roman I B.9'], ['R.xB.9', 'Roman III B.9'],
    ['F.xA.9', 'Roman IV A.9'], ['F.x5.13', 'Roman IV 5.13']]) {
    await page.goto(index)
    await page.getByRole('searchbox').fill(id)
    await page.getByRole('link', {name: label, exact: true}).press('Enter')
    await page.waitForURL(/order-return\.html/)
    assert.ok((await page.getByRole('main').innerText()).includes(id), id)
  }
  const native = await enter(t, 320, false)
  await native.getByRole('link', {name: 'Roman IV 5.13'}).press('Enter')
  await native.waitForURL(/order-return\.html.*#reverse$/)
  assert.ok(await native.getByRole('textbox', {name: /5\.13/}).isVisible())
})

test('use book codes without matching articles or possessives in unrelated readings', async t => {
  const page = await enter(t, 1180)
  for (const [code, author, sample] of [
    ['A', 'Aluffi', 'mirror'], ['B', 'Bradley', 'sine-curve'], ['S', 'Smith', 'pair-codes'],
    ['L', 'Roman I', 'rail'], ['R', 'Roman III', 'unique-left-identity'], ['F', 'Roman IV', 'fixing']
  ]) {
    const files = await results(page, code)
    assert.ok(files.includes(sample + '.html'), code)
    assert.deepEqual(files, await results(page, author), code)
  }
  for (const id of ['A 4.9', 'A.x0', 'A.x1', 'A topology']) {
    assert.deepEqual(await results(page, id), [], id)
  }
  assert.deepEqual(await results(page, 'B topology'), await results(page, 'B'))
  assert.deepEqual(await results(page, 'A III'), ['zero-divisors.html', 'balance.html'])
  assert.deepEqual(await results(page, 'a subgroup lose a step'), ['conjugators.html'])
})

test('warn before sending a reader past the solution to reach 11.20', async t => {
  const page = await enter(t, 320)
  assert.deepEqual(await results(page, 'F.x11.20'), ['finite-towers.html'])
  const row = page.getByRole('listitem').filter({ hasText: /11\.20/ })
  assert.match(await row.innerText(), /worked solution/i)
  await row.getByRole('link').press('Enter')
  await page.waitForURL(/finite-towers\.html$/)
  const next = page.getByText(/^11\.20/)
  assert.ok(!await next.isVisible())
  await page.getByText(/^Worked solution/).press('Enter')
  await next.waitFor({state: 'visible'})
})

test('find an exercise by edition or name and recover from an empty search', async t => {
  const page = await enter(t, 1180)
  const search = page.getByRole('searchbox')
  const home = page.url()
  for (const [query, lesson] of [
    ['Roman I Exercise 7.23', 'involution'], ['F.x11.19', 'finite-towers'],
    ['Aluffi VII.3.5', 'straightedge'], ['B 3.5', 'filter-net'],
    ['R.x1.6', 'unique-left-identity'], ['B.3.5', 'filter-net'],
    ['partitions of unity', 'weights'], ['circle coverings', 'dial'],
    ['Smith 48', 'product-swap'], ['R.x1.8', 'sequence-rings'], ['F.x11.1', 'subfields'],
    ['Sierpinski', 'sierpinski'], ['subgroup lose a step', 'conjugators']
  ]) {
    assert.deepEqual(await results(page, query), [lesson + '.html'], query)
  }
  await search.fill('B 99.99')
  assert.match(await page.getByRole('status').innerText(), /no |0 /i)
  assert.equal(page.url(), home)
  await search.press('Tab')
  await page.keyboard.press('Enter')
  assert.equal(await search.inputValue(), '')
  assert.ok(await page.getByRole('link', {name: 'Which promises can you keep?'}).isVisible())
})

test('take a first question by keyboard, or recognise a familiar technique', async t => {
  for (const width of [320, 1240]) {
    const page = await enter(t, width)
    const go = async name => {
      const link = page.getByRole('link', {name})
      await link.press('Enter')
      await page.waitForLoadState()
    }
    await go(/try the dial/i)
    assert.match(page.url(), /pair-codes\.html$/)
    await page.goto(index)
    await go(/find a reading/i)
    await page.keyboard.press('Tab')
    const search = page.getByRole('searchbox')
    assert.ok(await search.evaluate(e => e === document.activeElement))
    for (const [phrase, lesson] of [['double counting', 'orbit-counting'], ['undo one solution', 'orbit-stabiliser']]) {
      await search.fill(phrase)
      assert.ok(await page.getByRole('region', {name: /find/i})
        .locator('a[href="' + lesson + '.html"]:visible').first().isVisible(), phrase)
    }
    await search.fill('')
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
  }
})

test('use the constituent lessons without building the longer readings', async t => {
  const page = await enter(t, 320, false)
  await page.getByText(/assemble.*reading/i).first().press('Enter')
  const visible = await page.locator('body').innerText()
  assert.ok(await page.getByRole('link', {name: /direct products, exercise 11/i}).isVisible())
  for (const [command, file] of [
    ['product_reading', 'product-return'], ['orbit_reading', 'orbit-return'],
    ['function_reading', 'functions'], ['paired_reading', 'paired-reading']
  ]) {
    assert.ok(visible.includes('python3 tools/' + command + '.py'))
    assert.ok(visible.includes(file + '.html'))
  }
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
  await page.getByText(/^Browse by technique/).press('Enter')
  await page.getByRole('link', {name: 'Double counting'}).press('Enter')
  await page.waitForURL(/orbit-counting\.html$/)
})

for (const scripts of [true, false]) {
  test('take the dial through sets and groups by keyboard without opening answers, scripts ' + scripts, async t => {
    const dial = await enter(t, 320, scripts)
    await dial.getByRole('link', {name: /try the dial/i}).press('Enter')
    await dial.waitForURL(/pair-codes\.html$/)

    async function visit(page, attempt, question, warning, destination) {
      const prediction = page.getByRole('textbox', {name: /prediction/i})
      await prediction.fill(attempt)
      const next = page.getByRole('region', {name: /optional/i})
      assert.ok(await next.isVisible(), 'offer a detour with all answers closed')
      const invitation = await next.innerText()
      assert.match(invitation, warning)
      assert.match(invitation, /close.*tab.*return/i)
      assert.doesNotMatch(invitation, /ℤ|integer|cyclic|fails|suffices/i)
      const note = next.getByRole('textbox', {name: /question/i})
      await note.fill(question)
      await note.press('Tab')
      const link = next.getByRole('link', {name: /new tab/i})
      assert.ok(await link.evaluate(a => a === document.activeElement))
      assert.equal(await page.locator('details[open]').count(), 0)
      const [tab] = await Promise.all([page.waitForEvent('popup'), page.keyboard.press('Enter')])
      await tab.waitForLoadState()
      assert.equal(tab.url(), new URL(destination, index).href)
      assert.ok(await tab.evaluate(() => window.opener === null))
      async function resume() {
        await tab.close()
        assert.equal(await prediction.inputValue(), attempt)
        assert.equal(await note.inputValue(), question)
        assert.equal(await page.locator('details[open]').count(), 0)
        assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
      }
      return { tab, resume }
    }

    const sets = await visit(dial, 'East', 'Can I try one cue at a time?',
      /works through.*sets/i, 'product-test.html')
    const groups = await visit(sets.tab, 'I need to check both maps.', 'Which readings can I request?',
      /example.*states.*prove/i, 'one-probe.html')
    await groups.tab.getByRole('textbox', {name: /prediction/i}).fill('Try addition modulo two.')
    assert.equal(await groups.tab.locator('details[open]').count(), 0)
    await groups.resume()
    await sets.resume()
  })

  test('take B 3.5 through cofinality and back to the proof, scripts ' + scripts, async t => {
    const page = await enter(t, 320, scripts)
    const follow = name => page.getByRole('link', {name, exact: true}).press('Enter')
    if (scripts) await page.getByRole('searchbox').fill('B.x3.5')
    else await follow('Topology')
    await follow('3.5')
    await page.waitForURL(/filter-net\.html#challenge$/)
    const task = page.getByRole('region', {name: /3\.5/})
    const note = task.getByRole('textbox')
    const attempt = 'Could the clock use the same day twice?'
    await note.fill(attempt)
    await task.getByText(/^Hint a1/).press('Enter')
    const [detour] = await Promise.all([page.waitForEvent('popup'), follow('the retained stages')])
    await detour.waitForLoadState()
    assert.match(detour.url(), /cofinal-stages\.html$/)
    await detour.getByRole('textbox').first().fill('Which sheets include 3?')
    await detour.close()
    await follow('Resume the whole exercise')
    assert.ok(await note.evaluate(field => field === document.activeElement))
    await page.getByText(/^Sources and evidence/).press('Enter')
    const [evidence] = await Promise.all([
      Promise.race([
        page.waitForEvent('popup').then(tab => ({ tab })),
        page.waitForEvent('download').then(file => ({ file }))
      ]),
      follow('Strict indices')
    ])
    const proof = evidence.tab ? await evidence.tab.locator('body').innerText() :
      readFileSync(await evidence.file.path(), 'utf8')
    assert.match(proof, /FilterNet\.subsequence/)
    if (evidence.tab) await evidence.tab.close()
    assert.equal(await note.inputValue(), attempt)
    assert.doesNotMatch(await task.innerText(), /unique peak/)
    // Back past the return to the text box, then back to the index.
    await page.goBack()
    await page.goBack()
    assert.equal(page.url().split('#')[0], index)
    assert.equal(new URL(page.url()).search, '')
    assert.ok(!(await page.locator('body').innerText()).includes(attempt))
  })
}

test('the subgroup inquiry opens before its name but still answers a name search', async t => {
  const page = await enter(t, 320)
  const inquiry = page.getByRole('listitem').filter({ hasText: /which moves can we undo/i })
  assert.doesNotMatch(await inquiry.innerText(), /normali[sz]er/i)
  assert.deepEqual(await results(page, 'normalisers'), ['one-way.html'])
  await inquiry.getByRole('link').press('Enter')
  assert.match(page.url(), /one-way\.html$/)
})
