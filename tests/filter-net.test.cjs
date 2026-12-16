const assert = require('node:assert/strict')
const { test } = require('node:test')
const { readFile } = require('node:fs/promises')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, anchor = '', javaScriptEnabled = true, lesson = 'filter-net') {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({
    javaScriptEnabled, offline: true, viewport: { width: 320, height: 720 }
  })
  context.setDefaultTimeout(3000)
  context.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  const page = await context.newPage()
  await page.goto(pathToFileURL('library/study/' + lesson + '.html').href + anchor)
  return page
}
const region = (page, name) => page.getByRole('region', { name })
const follow = (page, name) => page.getByRole('link', { name }).press('Enter')
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
const find = (page, term) => page.evaluate(t => window.find(t), term)

test('attempt all of B 3.5 before splitting off the subnet challenge', async t => {
  const page = await open(t)
  const task = region(page, /3\.5/)
  assert.match(await task.innerText(), /subsequence.*rational.*directed.*B ⊆ A.*π.*both.*converge/is)
  assert.match(await task.innerText(), /nonempty.*preorder.*every.*open/is)
  const note = task.getByRole('textbox')
  await note.fill('Does a repeated term settle it?')
  assert.equal(await find(page, 'unique peak'), false)
  await task.getByText(/^Hint a1/).press('Enter')
  assert.equal(await find(page, 'unique peak'), false)
  await task.getByText(/^Hint a2/).press('Enter')
  assert.doesNotMatch(await task.innerText(), /1\s*\/\s*\(n \+ 2\)/)
  const answer = task.getByText(/^Solve a /)
  await answer.press('Enter')
  assert.match(await task.innerText(), /induction.*1\s*\/\s*\(n \+ 2\).*unique peak.*2k.*strictly/is)
  assert.match(await task.innerText(), /φ\(2k\) = k.*φ\(2k \+ 1\) = k/s)
  assert.doesNotMatch(await task.innerText(), /A ∩ B/)
  await fits(page)
  await answer.press('Enter')
  assert.equal(await find(page, 'unique peak'), false)
  await follow(page, /retry 3\.5/i)
  assert.equal(await note.inputValue(), 'Does a repeated term settle it?')
})

for (const scripted of [true, false]) {
  test('enter the challenge directly and run both inclusions without opening a · scripts ' + scripted, async t => {
    const page = await open(t, '#challenge', scripted)
    await page.getByRole('radio', { name: /know about tails/ }).check()
    const task = region(page, /3\.5/)
    assert.doesNotMatch(await page.getByRole('main').innerText(), /keep leaving/)
    const note = task.getByRole('textbox')
    await note.fill('Do I have to choose one representative for every set?')
    await task.getByText(/^Hint b/).press('Enter')
    assert.doesNotMatch(await task.innerText(), /\(A, y\)/)
    await task.getByText(/^Hint c/).press('Enter')
    assert.doesNotMatch(await task.innerText(), /\(A, y\)/)
    await task.getByText(/^Solve b/).press('Enter')
    assert.match(await task.innerText(), /A ∩ B.*F ⊆ E.*E\(π\) ⊆ F.*\(A, y\).*open/is)
    assert.doesNotMatch(await task.innerText(), /unique peak/)
    await fits(page)
    await follow(page, /retry 3.5/i)
    assert.equal(await note.evaluate(el => document.activeElement === el), true)
    assert.match(await note.inputValue(), /representative/)
  })
}

for (const scripted of [true, false]) {
  test('try the two-point trap without prior exercises · scripts ' + scripted, async t => {
    const page = await open(t, '#switch', scripted)
    const trap = region(page, /switch/i)
    assert.match(await trap.innerText(), /off.*on.*pair.*⊆.*every/is)
    await trap.getByRole('textbox').fill('Can a tie be broken?')
    await trap.getByText(/^Switch hint 1/).press('Enter')
    await trap.getByText(/^Switch hint 2/).press('Enter')
    await trap.getByText(/^Check the switch/).press('Enter')
    assert.match(await trap.innerText(), /both directions.*singletons.*empty.*no net/is)
    if (scripted) assert.equal(await find(page, 'unique peak'), false)
    await follow(page, /resume the switch/i)
    assert.equal(await trap.getByRole('textbox').inputValue(), 'Can a tie be broken?')
    await fits(page)
  })
}

for (const scripted of [true, false]) {
  test('an infinite signal as one reading, then back to the original cards · scripts ' + scripted, async t => {
    const page = await open(t, '#signals', scripted, 'countable-base')
    const note = page.getByRole('textbox', { name: /signal/i })
    await note.fill('What if I give the whole card?')
    const [other] = await Promise.all([page.waitForEvent('popup'), follow(page, /one signal per stage/i)])
    await other.waitForLoadState()
    assert.match(other.url(), /filter-net\.html#archive$/)
    const archive = region(other, /archive/i)
    assert.match(await archive.innerText(), /signal.*beat.*every.*stage.*sequence/is)
    await archive.getByRole('textbox').fill('Can I use a different clock?')
    await archive.getByText(/^Archive hint 1/).press('Enter')
    await archive.getByText(/^Archive hint 2/).press('Enter')
    assert.doesNotMatch(await archive.innerText(), /uncountable/)
    await archive.getByText(/^Solve the archive/).press('Enter')
    assert.match(await archive.innerText(), /all.off.*every signal.*range.*countable.*uncountable/is)
    await fits(other)
    await follow(other, /back to the archive/i)
    assert.match(await archive.getByRole('textbox').inputValue(), /different clock/)
    await other.close()
    assert.match(await note.inputValue(), /whole card/)
    assert.doesNotMatch(await region(page, /signal/i).innerText(), /flip/)
  })
}

test('follow the exact draft arguments after a cofinality detour and return', async t => {
  const page = await open(t, '#challenge')
  const note = region(page, /3\.5/).getByRole('textbox')
  await note.fill('Does the index map have to be one-to-one?')
  const [book] = await Promise.all([page.waitForEvent('popup'), follow(page, /retained stages/i)])
  await book.waitForLoadState()
  assert.match(book.url(), /cofinal-stages\.html/)
  assert.match(await book.getByRole('main').innerText(), /common stage/i)
  await book.close()
  assert.equal(await find(page, 'fromTail'), false)
  await page.getByText(/^Sources and evidence/).press('Enter')
  await fits(page)
  await follow(page, /resume the whole/i)
  assert.match(await note.inputValue(), /one-to-one/)
})

for (const scripted of [true, false]) {
  test('inspect evidence by keyboard and keep the open hint and notes · scripts ' + scripted, async t => {
    const page = await open(t, '#challenge', scripted)
    const original = page.url()
    const task = region(page, /3\.5/)
    const note = task.getByRole('textbox')
    await note.fill('Does a common later set have a point?')
    await task.getByText(/^Hint b/).press('Enter')
    await page.getByText(/^Sources and evidence/).press('Enter')
    for (const [label, expected] of [
      ['Page map', /B\.x3\.5\.d/], ['Whole task', /x\.top\.net\.intact/],
      ['Filter conventions', /bookProper/], ['Strict indices', /FilterNet\.subsequence/],
      ['Dated frames', /Arche\.FilterNet\.replay/], ['Common stage', /Arche\.FilterNet\.index/],
      ['Tail test', /recordProper/], ['Into the record', /fromMember/],
      ['Out of the record', /fromTail/], ['Open sets', /Arche\.FilterNet\.convergence/],
      ['Switch solution', /switchTest/], ['Archive solution', /FilterNet\.archive/],
      ['Proof guide', /B\.x3\.14/], ['Lean source', /theorem fromTail/], ['Import checks', /import Arche/]
    ]) {
      const [result] = await Promise.all([
        Promise.race([
          page.waitForEvent('popup').then(tab => ({ tab })),
          page.waitForEvent('download').then(download => ({ download })),
          page.waitForEvent('framenavigated').then(() => assert.fail(label + ' replaced the lesson'))
        ]),
        page.getByRole('link', { name: label, exact: true }).press('Enter')
      ])
      if (result.tab) {
        assert.equal(await result.tab.evaluate(() => window.opener === null), true)
        assert.match(await result.tab.locator('body').innerText(), expected)
        await result.tab.close()
      } else {
        const path = await result.download.path()
        assert.match(await readFile(path, 'utf8'), expected)
      }
      assert.equal(page.url(), original)
      assert.ok(await page.getByRole('link', { name: 'Page map', exact: true }).isVisible())
      assert.equal(await note.inputValue(), 'Does a common later set have a point?')
      assert.match(await task.innerText(), /owe a point/)
      assert.doesNotMatch(await task.innerText(), /A ∩ B/)
    }
    await follow(page, /resume the whole/i)
    assert.equal(await note.evaluate(el => document.activeElement === el), true)
  })
}
