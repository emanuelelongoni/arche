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
  const destinations = new Set(links.map(link => link.split('#')[0]))
  destinations.delete(index)
  assert.deepEqual(destinations, new Set(readings.map(file => pathToFileURL(study + file).href)))
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
})

test('every destination, even inside a disclosure, exists and opens at a visible place', async t => {
  const page = await enter(t, 1180)
  const links = await page.evaluate(() => [...new Set(Array.from(document.links, a => a.href))])
  const allowed = new Set([index, ...readings.map(file => pathToFileURL(study + file).href)])
  for (const link of links) {
    const [url, id] = link.split('#')
    assert.ok(allowed.has(url), link)
    if (id) {
      await page.goto(link)
      assert.ok(await page.locator('#' + id).isVisible(), link)
    }
  }
})

test('find an exercise by edition or name and recover from an empty search', async t => {
  const page = await enter(t, 1180)
  const search = page.getByRole('searchbox')
  const home = page.url()
  for (const [query, lesson] of [
    ['Roman I Exercise 7.23', 'involution'], ['F.x11.19', 'finite-towers'],
    ['Aluffi VII.3.5', 'straightedge'], ['B 3.5', 'filter-net'],
    ['R.x1.6', 'unique-left-identity'], ['B.3.5', 'filter-net'],
    ['Sierpinski', 'sierpinski'], ['subgroup lose a step', 'conjugators']
  ]) {
    await search.fill(query)
    const files = await page.getByRole('region', {name: /find/i}).getByRole('link').evaluateAll(all => [...new Set(all
      .map(a => a.pathname.split('/').pop()).filter(f => f !== 'index.html'))])
    assert.deepEqual(files, [lesson + '.html'], query)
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
