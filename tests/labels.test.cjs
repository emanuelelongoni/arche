const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, fragment, javaScriptEnabled) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ offline: true, javaScriptEnabled, viewport: { width: 320, height: 720 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(2500)
  await page.goto(pathToFileURL('library/study/labels.html').href + fragment)
  return page
}

const read = region => region.innerText()
const reveal = (region, name) => region.getByText(name).press('Enter')
const link = (region, name) => region.getByRole('link', { name }).press('Enter')
const fits = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)
const focused = field => field.evaluate(node => node === document.activeElement)

test('test both labels on one group, keeping the search distinct from a lower bound', async t => {
  const page = await open(t, '#labels', true)
  const task = page.getByRole('region', { name: /labels/i })
  const note = task.getByRole('textbox')
  assert.match(await read(task), /each positive divisor/)
  assert.match(await read(task), /characteristic/)
  await note.fill('Does another candidate mean I can move this one?')
  await reveal(task, /^First hint/)
  assert.equal(await page.evaluate(() => window.find('Klein')), false)
  await reveal(task, /^Second hint/)
  assert.doesNotMatch(await read(task), /Klein/)
  await reveal(task, /^Check both/)
  assert.match(await read(task), /0 and 2 double to zero/)
  assert.match(await read(task), /Klein/)
  assert.match(await read(task), /swap/i)
  assert.doesNotMatch(await read(task), /Lagrange/)
  await link(task, /revisit/i)
  assert.ok(await focused(note))
  assert.ok(await fits(page))
})

for (const scripts of [true, false]) {
  test('enter at minimality and see existence and exclusion for both claims, scripts ' + scripts, async t => {
    const page = await open(t, '#minimum', scripts)
    const task = page.getByRole('region', { name: /small/i })
    const note = task.getByRole('textbox')
    assert.match(await read(task), /positive divisor/)
    assert.match(await read(task), /characteristic/)
    assert.doesNotMatch(await read(task), /Klein/)
    await note.fill('What if a divisor never occurs?')
    await reveal(task, /^First hint/)
    await reveal(task, /^Second hint/)
    assert.doesNotMatch(await read(task), /Klein/)
    await reveal(task, /^Compare/)
    assert.match(await read(task), /Lagrange/)
    assert.match(await read(task), /Klein/)
    assert.match(await read(task), /only subgroup/)
    assert.match(await read(task), /automorphism/)
    assert.ok(await fits(page))
    await link(task, /return.*labels/i)
    assert.ok(await focused(page.getByRole('textbox', { name: /information/i })))
    await link(page, /how small/i)
    assert.equal(await note.inputValue(), 'What if a divisor never occurs?')
  })
}

for (const scripts of [true, false]) {
  test('enter at extension, detour to maps, test two commuting squares and return, scripts ' + scripts, async t => {
    const page = await open(t, '#extension', scripts)
    const task = page.getByRole('region', { name: /larger/i })
    const note = task.getByRole('textbox')
    assert.match(await read(task), /C₄ × C₂/)
    assert.match(await read(task), /injective/)
    assert.match(await read(task), /automorphism/)
    assert.match(await read(task), /F\(j\(v\)\) = j\(f\(v\)\)/)
    await task.getByRole('img', { name: /first f.*then j/i }).waitFor()
    await note.fill('Does a second switch change what the first one can do?')
    const popup = page.waitForEvent('popup')
    await link(task, /controller/i)
    const guest = await popup
    await guest.getByRole('heading', { name: /swap the labels/i }).waitFor()
    await guest.close()
    await link(task, /resume/i)
    assert.ok(await focused(note))
    await task.getByRole('radio', { name: /know/i }).press('Space')
    assert.doesNotMatch(await read(task), /controller/i)
    await reveal(task, /^First hint/)
    await reveal(task, /^Second hint/)
    assert.doesNotMatch(await read(task), /cannot extend|F\(u, y\) =/)
    await reveal(task, /^Compare/)
    assert.match(await read(task), /cannot extend/)
    assert.match(await read(task), /F\(u, y\) =/)
    assert.ok(await fits(page))
    await link(task, /return.*labels/i)
    assert.ok(await focused(page.getByRole('textbox', { name: /information/i })))
    await link(page, /larger panel/i)
    assert.match(await note.inputValue(), /second switch/)
  })
}

for (const scripts of [true, false]) {
  test('inspect the proofs by keyboard and resume a partial attempt, scripts ' + scripts, async t => {
    const page = await open(t, '', scripts)
    const original = page.url()
    const task = page.getByRole('region', { name: /labels/i })
    const note = task.getByRole('textbox')
    await note.fill('Keep this question about two rivals')
    await reveal(task, /^First hint/)
    await reveal(page, /^Inspect the evidence/)
    for (const [label, expected] of [
      ['Rival pairs', /grp\.zoo\.false-abelian-one-subgroup-per-divisor/],
      ['Moving a mark', /grp\.zoo\.false-subgroups-of-abelian-groups-are-characteristic/],
      ['Search', /tech\.search-the-small-groups-first/],
      ['Size proof', /Arche\.Labels\.belowFour/],
      ['Extension', /Arche\.Labels\.shortcuts/],
      ['Return', /Arche\.Labels\.returnToMarks/],
      ['Lean source', /theorem bothMinima/],
      ['Type checks', /#print axioms returnToMarks/],
      ['Proof guide', /M090\.q01/]
    ]) {
      const item = page.getByRole('link', { name: label, exact: true })
      const [arrival] = await Promise.all([
        Promise.race([
          page.waitForEvent('popup').then(tab => ({ tab })),
          page.waitForEvent('download').then(download => ({ download })),
          page.waitForEvent('framenavigated').then(() => assert.fail(label + ' replaced my notes'))
        ]),
        item.press('Enter')
      ])
      if (arrival.tab) {
        assert.equal(await arrival.tab.evaluate(() => window.opener === null), true)
        assert.match(await arrival.tab.locator('body').innerText(), expected)
        await arrival.tab.close()
      } else {
        const { readFile } = require('node:fs/promises')
        assert.match(await readFile(await arrival.download.path(), 'utf8'), expected)
      }
      assert.equal(page.url(), original)
      assert.match(await read(task), /two rivals/)
      assert.doesNotMatch(await read(task), /Klein/)
    }
    await link(page, /resume my labels/i)
    assert.ok(await focused(note))
    assert.equal(await note.inputValue(), 'Keep this question about two rivals')
    assert.ok(await fits(page))
  })
}

test('revisit the same two tables with hidden moves before leaving the marks, without scripts', async t => {
  const page = await open(t, '#labels', false)
  const task = page.getByRole('region', { name: /labels/i })
  const note = task.getByRole('textbox')
  await note.fill('What happens after two identical moves?')
  await reveal(task, /^Check both/)
  const [guest] = await Promise.all([page.waitForEvent('popup'), link(task, /two clicks/i)])
  await guest.getByRole('heading', { name: /build the switch/i }).waitFor()
  await reveal(guest, /^Compare the switches/)
  assert.match(await guest.locator('body').innerText(), /hidden moves/)
  await guest.close()
  await link(task, /revisit/i)
  assert.ok(await focused(note))
  assert.equal(await note.inputValue(), 'What happens after two identical moves?')
  assert.ok(await fits(page))
})
