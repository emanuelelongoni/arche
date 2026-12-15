const assert = require('node:assert/strict')
const { execFileSync, spawnSync } = require('node:child_process')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

const archive = process.env.ARCHE_M099_ARCHIVE === '1'

async function reading(t) {
  const args = archive ? ['--archive'] : []
  const built = execFileSync('python3', ['tools/paired_reading.py', ...args], { encoding: 'utf8' }).trim()
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ offline: true, viewport: { width: 320, height: 740 } })
  page.setDefaultTimeout(2500)
  await page.goto(pathToFileURL(built).href)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
async function visit(page, name) {
  const [route] = await Promise.all([
    page.waitForEvent('popup'),
    page.getByRole('link', { name }).press('Enter')
  ])
  await route.waitForLoadState()
  route.setDefaultTimeout(2500)
  return route
}

test('exercise 11 retains the forbidden map, separate answers and the first attempt across editions', async t => {
  const page = await reading(t)
  if (archive) {
    assert.match(await read(page), /376511c9.*both lesson digests match/is)
  } else {
    assert.match(await read(page), /catalogue.*archive.*unchecked/is)
  }
  await reveal(page, /Fable.*exercise 11/i)
  assert.match(await read(page), /subgroup.*integers.*without constructing any map/is)
  const attempt = page.getByRole('textbox', { name: /exercise 11/i })
  await attempt.fill('Which pair of arrows can I compare?')
  assert.equal(await page.evaluate(() => window.find('inclusion')), false)

  const groups = await visit(page, /Astra.*exercise 11/i)
  assert.match(await read(groups), /subgroup.*integers.*without constructing any map/is)
  await reveal(groups, /Hint 1.*uniqueness/i)
  assert.doesNotMatch(await read(groups), /inclusion/i)
  await reveal(groups, /Compare with the exercise/i)
  assert.match(await read(groups), /inclusion.*constant map.*integer powers/is)
  await groups.close()

  assert.equal(await attempt.inputValue(), 'Which pair of arrows can I compare?')
  await reveal(page, /Read the solution/i)
  assert.match(await read(page), /inclusion.*trivial homomorphisms.*existence half/is)
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
})

test('the same finite theorem admits a grid-only reading or a return through the trace', async t => {
  const page = await reading(t)
  await reveal(page, /Fable.*statement/i)
  assert.match(await read(page), /finite group.*finite set.*average/is)
  await reveal(page, /Read proof A/i)
  assert.match(await read(page), /stabiliser.*partition/is)
  assert.doesNotMatch(await read(page), /permutation matrices/i)
  const grid = await visit(page, /Astra.*table/i)
  await reveal(grid, /proof A.*count/i)
  assert.match(await read(grid), /orbit.stabiliser.*partition/is)
  assert.doesNotMatch(await read(grid), /basis|kernel/i)
  await grid.close()

  const trace = await visit(page, /Astra.*projection/i)
  assert.match(await read(trace), /finite group.*finite set.*linear action/is)
  assert.doesNotMatch(await read(trace), /orbit.stabiliser|orbit sums/i)
  await reveal(trace, /proof C.*projection/i)
  await reveal(trace, /evidence for C/i)
  assert.match(await read(trace), /orbit sums.*kernel.*adaptedTrace.*byProjection/is)
  await trace.close()

  await reveal(page, /Read proof C/i)
  assert.match(await read(page), /permutation matrices.*kernel.*two values of the trace/is)
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
})

test('a missing historical lesson cannot silently become a comparison against current extracts', () => {
  const result = spawnSync('python3', ['tools/paired_reading.py', '--archive'], {
    env: { ...process.env, GIT_DIR: '/dev/null' }, encoding: 'utf8'
  })
  assert.notEqual(result.status, 0)
  assert.match(result.stderr, /376511c9.*unavailable.*catalogue/is)
  assert.equal(result.stdout, '')
})

test('both sides share the reader’s starting knowledge without disclosing the two constructions', async t => {
  const page = await reading(t)
  assert.match(await read(page), /subgroups.*coordinatewise multiplication/is)
  assert.doesNotMatch(await read(page), /kernel|integer powers|orbit sums/i)
  await reveal(page, /Returning reader.*prior knowledge/i)
  assert.match(await read(page), /injectivity.*integer powers/is)
  await reveal(page, /Returning reader.*linear algebra/i)
  assert.match(await read(page), /without.*prior.*averag/is)
  assert.doesNotMatch(await read(page), /inclusion|orbit sums|fixed space/i)
  await reveal(page, /Prior encounter.*clue/i)
  assert.match(await read(page), /averaging projection.*fixed space/is)
})
