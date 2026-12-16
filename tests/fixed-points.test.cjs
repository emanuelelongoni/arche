const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, fragment = '', javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, offline: true, viewport: { width: 320, height: 720 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(2500)
  await page.goto(pathToFileURL('library/study/fixed-points.html').href + fragment)
  return page
}

const read = region => region.innerText()
const reveal = (region, name) => region.getByText(name).press('Enter')
const link = (region, name) => region.getByRole('link', { name }).press('Enter')
const fits = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)
const focused = field => field.evaluate(node => node === document.activeElement)

test('compare moves on three seats, then test the boundary on two', async t => {
  const page = await open(t)
  const task = page.getByRole('region', { name: /seats/i })
  const note = task.getByRole('textbox')
  await note.fill('Does the order of the group matter?')
  assert.match(await read(task), /even/i)
  assert.match(await read(task), /two seats/i)
  await reveal(task, /^First hint/)
  assert.equal(await page.evaluate(() => window.find('3 divides 6')), false)
  await reveal(task, /^Second hint/)
  assert.doesNotMatch(await read(task), /3 divides 6/)
  await reveal(task, /^Compare/)
  assert.match(await read(task), /3 divides 6/)
  assert.match(await read(task), /zero fixed/i)
  await link(task, /revisit/i)
  assert.ok(await focused(note))
  assert.ok(await fits(page))
})

test('enter at the orbit problem, visit the coset argument and skip the reminder', async t => {
  const page = await open(t, '#count')
  const task = page.getByRole('region', { name: /remainder/i })
  const note = task.getByRole('textbox')
  assert.match(await read(task), /prime/)
  assert.match(await read(task), /finite set/)
  await note.fill('Do all the moving orbits have the same size?')
  const popup = page.waitForEvent('popup')
  await link(task, /visit.*orbit/i)
  const guest = await popup
  await guest.getByRole('heading', { name: /gets there/i }).waitFor()
  await guest.close()
  await link(task, /resume/i)
  assert.ok(await focused(note))
  await task.getByRole('radio', { name: /know/i }).press('Space')
  assert.doesNotMatch(await read(task), /Visit orbit/)
  await reveal(task, /^First hint/)
  await reveal(task, /^Second hint/)
  assert.doesNotMatch(await read(task), /positive multiple/)
  await reveal(task, /^Check/)
  assert.match(await read(task), /orbit.stabiliser/i)
  assert.match(await read(task), /positive multiple/)
  assert.equal(await note.inputValue(), 'Do all the moving orbits have the same size?')
  assert.ok(await fits(page))
})

for (const scripts of [true, false]) {
  test('direct Sylow challenge, change the actor and return with the notes, scripts ' + scripts, async t => {
    const page = await open(t, '#sylow', scripts)
    const task = page.getByRole('region', { name: /sylow/i })
    const note = task.getByRole('textbox')
    assert.match(await read(task), /maximal/i)
    assert.match(await read(task), /conjugation/)
    assert.match(await read(task), /two distinct/)
    await note.fill('What if the point is itself an acting group?')
    await reveal(task, /^Facts you may use/)
    assert.match(await read(task), /inside N\(R\)/)
    const popup = page.waitForEvent('popup')
    await link(task, /normaliser problem/i)
    const guest = await popup
    await guest.getByRole('heading', { name: /moves can we undo/i }).waitFor()
    await guest.close()
    await link(task, /resume the Sylow/i)
    assert.ok(await focused(note))
    await reveal(task, /^First hint/)
    await reveal(task, /^Second hint/)
    assert.doesNotMatch(await read(task), /≡ 1|no fixed point/)
    await reveal(task, /^Follow/)
    assert.match(await read(task), /normaliser/)
    assert.match(await read(task), /≡ 1/)
    assert.match(await read(task), /no fixed point/)
    await link(task, /return.*seats/i)
    assert.ok(await focused(page.getByRole('textbox', { name: /my seats/i })))
    assert.equal(await note.inputValue(), 'What if the point is itself an acting group?')
    assert.ok(await fits(page))
  })
}

for (const scripts of [true, false]) {
  test('inspect the exact proofs without losing the open question, scripts ' + scripts, async t => {
    const page = await open(t, '#sylow', scripts)
    const original = page.url()
    const task = page.getByRole('region', { name: /sylow/i })
    const note = task.getByRole('textbox')
    await note.fill('Does normalising mean fixing every element?')
    await reveal(task, /^First hint/)
    await reveal(page, /^Inspect the evidence/)
    for (const [label, expected] of [
      ['Seat witness', /Arche\.FixedPoints\.evenFailure/],
      ['Counting solution', /grp\.actions\.fixed-point-congruence\.proof-orbit/],
      ['One Sylow', /grp\.sylow\.normaliser-p-elements/],
      ['All moves', /Arche\.FixedPoints\.allMoves/],
      ['Return solution', /Arche\.FixedPoints\.seatsAgain/],
      ['Lean source', /theorem countSylows/],
      ['Import checks', /#print axioms byOrbits/],
      ['Proof guide', /M088\.q01/]
    ]) {
      const item = page.getByRole('link', { name: label, exact: true })
      const [arrival] = await Promise.all([
        Promise.race([
          page.waitForEvent('popup').then(tab => ({ tab })),
          page.waitForEvent('download').then(download => ({ download })),
          page.waitForEvent('framenavigated').then(() => assert.fail(label + ' replaced the lesson'))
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
      assert.equal(await note.inputValue(), 'Does normalising mean fixing every element?')
      assert.match(await read(task), /fewer moves/)
      assert.doesNotMatch(await read(task), /≡ 1/)
    }
    await link(page, /resume my group choice/i)
    assert.ok(await focused(note))
    assert.ok(await fits(page))
  })
}

test('contrast the empty fixed set with one known singleton', async t => {
  const page = await open(t, '#count')
  const task = page.getByRole('region', { name: /remainder/i })
  await reveal(task, /^Check/)
  await reveal(task, /^One fixed point/)
  assert.match(await read(task), /centre/)
  assert.match(await read(task), /p − 1/)
  assert.ok(await fits(page))
})

test('visit the two-state action as arrows and resume a seat choice without scripts', async t => {
  const page = await open(t, '#seats', false)
  const task = page.getByRole('region', { name: /seats/i })
  const note = task.getByRole('textbox')
  await note.fill('A swap is enough.')
  await reveal(task, /^Compare/)
  const popup = page.waitForEvent('popup')
  await link(task, /two-state switch/i)
  const guest = await popup
  await reveal(guest, /^Worked solution/)
  await guest.getByRole('heading', { name: /as arrows/i }).waitFor()
  await guest.close()
  await link(task, /revisit/i)
  assert.ok(await focused(note))
  assert.equal(await note.inputValue(), 'A swap is enough.')
  assert.ok(await fits(page))
})
