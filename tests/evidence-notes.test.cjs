const assert = require('node:assert/strict')
const { execFileSync } = require('node:child_process')
const { readdirSync } = require('node:fs')
const { readFile } = require('node:fs/promises')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

const focus = process.env.ARCHE_EVIDENCE_READING

function lessons() {
  const study = 'library/study/'
  const pages = readdirSync(study).filter(f => f.endsWith('.html') && !f.endsWith('.template.html'))
  if (focus !== undefined) {
    const file = focus + '.html'
    assert.ok(pages.includes(file), 'Unknown evidence reading: ' + focus)
    return [study + file]
  }
  const build = (tool, ...args) =>
    execFileSync('python3', ['tools/' + tool + '.py', ...args], { encoding: 'utf8' }).trim()
  const registered = readdirSync('library/evidence/routes').filter(f => f.endsWith('.json')).map(f => f.slice(0, -5))
  return [
    ...pages.map(f => study + f),
    build('function_reading'), build('product_reading'), build('orbit_reading'),
    build('orbit_reading', '--without-example'), build('paired_reading'),
    ...(process.env.ARCHE_M099_ARCHIVE === '1' ? [build('paired_reading', '--archive')] : []),
    ...['one', 'every'].map(scope => build('study_revision', '--scope', scope)),
    build('study_revision', '--route', 'attachment'),
    ...registered.map(route => build('study_revision', '--route', route)),
    // The pinned Lake job also emits a dated snapshot of each registered lesson.
    ...(process.env.ARCHE_REBUILD === '1' ? registered.map(route =>
      build('validate_atoms', '--study', route).split('\n').at(-1)) : [])
  ]
}

function state(page) {
  return page.evaluate(() => ({
    url: location.href,
    top: scrollY,
    notes: Array.from(document.querySelectorAll('textarea'), field => field.value),
    open: Array.from(document.querySelectorAll('details[open] > summary'), summary => summary.innerText)
  }))
}

async function inspect(page, link, expected) {
  await link.focus()
  const before = await state(page)
  const target = await link.evaluate(a => a.href)
  const { promise, resolve } = Promise.withResolvers()
  const popup = tab => resolve({ tab })
  const download = file => resolve({ file })
  const navigation = frame => resolve({ replaced: frame.url() })
  const timer = setTimeout(() => resolve({}), 4000)
  page.on('popup', popup).on('download', download).on('framenavigated', navigation)
  try {
    await page.keyboard.press('Enter')
    const { tab, file, replaced } = await promise
    if (replaced) {
      await page.waitForLoadState()
      await page.goBack()
      const after = await state(page)
      assert.fail(replaced.split('/').pop() + ' replaced the lesson. After Back ' +
        after.notes.filter(Boolean).length + '/' + before.notes.filter(Boolean).length + ' notes and ' +
        after.open.length + '/' + before.open.length + ' disclosures')
    }
    assert.ok(tab || file, 'Could not open ' + target)
    try {
      if (tab) {
        await tab.waitForLoadState()
        assert.equal(tab.url(), target)
        assert.equal(await tab.evaluate(() => window.opener === null), true)
        assert.match(await tab.locator('body').innerText(), expected)
      } else {
        assert.equal(file.url(), target)
        assert.match(await readFile(await file.path(), 'utf8'), expected)
      }
    } finally {
      // A file download can win the event race and still open a blank
      // tab. Each reading owns its context, so close both kinds of visit.
      for (const guest of page.context().pages()) {
        if (guest !== page) await guest.close()
      }
    }
    assert.equal(page.context().pages().length, 1, 'Evidence visit left a tab open for ' + target)
    assert.deepEqual(await state(page), before)
    assert.ok(await link.evaluate(a => a === document.activeElement))
    return Boolean(file)
  } finally {
    clearTimeout(timer)
    page.off('popup', popup).off('download', download).off('framenavigated', navigation)
  }
}

test('return from local proof evidence to the same unfinished ring argument', { skip: focus !== undefined }, async t => {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  for (const javaScriptEnabled of [true, false]) {
    const page = await browser.newPage({ javaScriptEnabled, offline: true, viewport: { width: 320, height: 720 } })
    page.setDefaultTimeout(4000)
    await page.goto(pathToFileURL('library/study/unique-left-identity.html').href + '#work')
    const note = page.getByRole('textbox', { name: 'Your attempt' })
    const attempt = 'Could I add b − be to the identity?'
    await note.fill(attempt)
    await page.getByText(/^Hint 1/).press('Enter')
    await page.getByText('Sources and evidence').press('Enter')
    for (const [name, expected] of [
      ['source map', /R\.x1\.6/], ['ring convention', /ring\.one-sided-identity/],
      ['Lean source', /theorem twoSided/], ['replay instructions', /Can the identity change sides/]
    ]) {
      await inspect(page, page.getByRole('link', { name, exact: true }), expected)
    }
    assert.equal(await note.inputValue(), attempt)
    assert.ok(await page.getByText(/another candidate/).isVisible())
    assert.ok(!await page.getByText(/Find the difference/).isVisible())
    await page.getByRole('link', { name: 'Return to your attempt' }).press('Enter')
    assert.ok(await note.evaluate(field => field === document.activeElement))
    await page.close()
  }
})

// With scripts off the reader exposes the complete list of native disclosures,
// including the ones whose contents are detached until opened when scripts run.
function guide(page) {
  return page.evaluate(() => {
    const review = location.pathname.includes('/paired-reading')
    const evidence = a => a.protocol === 'file:' && (review || !a.pathname.endsWith('.html'))
    const paths = elements => {
      const prompts = new Set()
      for (const element of elements) {
        for (let d = element.closest('details'); d; d = d.parentElement?.closest('details')) {
          prompts.add(d.querySelector('summary').textContent.trim())
        }
      }
      return [...prompts]
    }
    const files = Array.from(document.links).filter(evidence)
    const fields = Array.from(document.querySelectorAll('textarea'))
    return {
      fields: paths(fields), sources: paths(files),
      articles: Array.from(document.querySelectorAll('article[id]:has(textarea)'), a => '#' + a.id),
      files: files.length, notes: fields.length, review
    }
  })
}

async function reveal(page, labels) {
  const summaries = page.locator('details:not([open]) > summary:visible')
  while (true) {
    const index = (await summaries.allTextContents()).findIndex(text => labels.includes(text.trim()))
    if (index < 0) return
    await summaries.nth(index).press('Enter')
    assert.ok(await page.evaluate(() => document.activeElement.parentElement.open), 'Disclosure stayed closed')
  }
}

async function exercise(page, route, scripted) {
  await reveal(page, route.fields)
  const notes = await page.locator('textarea:visible').all()
  assert.ok(notes.length)
  if (!scripted) assert.equal(notes.length, route.notes)
  for (const [i, note] of notes.entries()) await note.fill('Test with a small example ' + (i + 1))
  const hint = page.locator('summary:visible').filter({ hasText: /hint/i }).first()
  if (!route.review) await hint.press('Enter')
  // This optional example makes two extra proof links available.
  const lamp = page.locator('summary:visible').filter({ hasText: /^Try a lamp$/ })
  if (await lamp.count()) await lamp.press('Enter')
  await reveal(page, route.sources)
  const links = page.locator('a[href]:visible')
  const indexes = await links.evaluateAll((all, review) => all.flatMap((a, i) =>
    a.protocol === 'file:' && (review || !a.pathname.endsWith('.html')) ? [i] : []), route.review)
  assert.ok(indexes.length, 'No evidence available')
  if (!scripted) assert.equal(indexes.length, route.files)
  let downloads = 0
  for (const i of indexes) if (await inspect(page, links.nth(i), /\S/)) downloads++
  return { notes: notes.length, visits: indexes.length, downloads }
}

// These readings keep all attempts in one document and show one question at a time.
// Traverse each twice so every evidence visit protects all the notes.
const questionSets = {
  'library/study/dial.html': {
    entries: ['#lap', '#repair'],
    expected: /Gear|M081/
  },
  'library/study/cube-routes.html': {
    entries: ['#missing', '#moves', '#series', '#exchange'],
    expected: /CubeRoutes|F\.p147-150\.cube/
  },
  'library/study/straightedge.html': {
    entries: ['#double', '#ink', '#build', '#return'],
    expected: /Straightedge/
  }
}

async function exerciseQuestions(page, url, route, {entries, expected}) {
  const notes = []
  const visited = new Set()
  let visits = 0
  let downloads = 0
  assert.equal(route.notes, entries.length)
  for (const entry of entries) {
    await page.goto(url + entry)
    const question = page.locator(entry)
    assert.ok(await question.isVisible())
    const attempt = 'Check my first idea for ' + entry
    await question.getByRole('textbox').fill(attempt)
    notes.push(attempt)
    const hints = question.locator('summary').filter({ hasText: /hint/i })
    assert.equal(await hints.count(), 2)
    for (const hint of await hints.all()) await hint.press('Enter')
  }
  for (const entry of entries) {
    await page.goto(url + entry)
    const question = page.locator(entry)
    assert.ok(await question.isVisible())
    const hints = question.locator('details[open] > summary:visible').filter({ hasText: /hint/i })
    assert.equal(await hints.count(), 2)
    await reveal(page, route.sources)
    const links = page.locator('a[href]:visible')
    // Opening another answer can insert links before the shared sources.
    // Count each occurrence within its question, including repeated destinations.
    const files = await links.evaluateAll(all => all.flatMap((a, i) => {
      if (a.protocol !== 'file:' || a.pathname.endsWith('.html')) return []
      const section = a.closest('section')
      const peers = all.filter(link => link.closest('section') === section)
      return [{ i, position: [section?.id ?? 'shared', peers.indexOf(a)].join('/') }]
    }))
    assert.ok(files.length)
    for (const { i, position } of files) {
      const link = links.nth(i)
      assert.equal(await link.getAttribute('target'), '_blank')
      assert.match(await link.getAttribute('rel'), /\bnoopener\b/)
      if (await inspect(page, link, expected)) downloads++
      visited.add(position)
      visits++
    }
    assert.deepEqual((await state(page)).notes, notes)
  }
  assert.equal(visited.size, route.files)
  return { notes: notes.length, visits, downloads }
}

const variants = {
  'conjugators.html': ['?scope=one'],
  'orbit-stabiliser.html': ['?practice=map', '?practice=fibre'],
  'order-return.html': ['?practice=R.xB.9', '?practice=F.xA.9', '?practice=F.x5.13'],
  'tower-return.html': ['?practice=mixed'],
  'zero-divisors.html': ['?practice=matrix']
}

test('unsaved notes survive local evidence visits on every offline reading', async t => {
  const options = { offline: true, viewport: { width: 320, height: 720 } }
  for (const path of lessons()) {
    // Keep the attempts for a reading together. Release its browser and
    // downloads even if a visit fails or times out.
    const browser = await chromium.launch()
    try {
      const native = await browser.newPage({ ...options, javaScriptEnabled: false })
      const scripted = await browser.newPage(options)
      native.setDefaultTimeout(4000)
      scripted.setDefaultTimeout(4000)
      const url = pathToFileURL(path).href
      await native.goto(url)
      const route = await guide(native)
      if (!route.notes) {
        assert.equal(focus, undefined, path + ' has no notes to exercise')
        continue
      }
      assert.ok(route.files, path + ' has no evidence links')
      if (questionSets[path]) {
        for (const [mode, page] of [['without', native], ['with', scripted]]) {
          await t.test(path + ' ' + mode + ' scripts', async sub => {
            const result = await exerciseQuestions(page, url, route, questionSets[path])
            sub.diagnostic(result.notes + ' notes, ' + result.visits + ' visits, ' + result.downloads + ' downloads')
          })
        }
        continue
      }
      const entries = route.articles.length ? route.articles : ['', ...(variants[path.split('/').pop()] || [])]
      for (const entry of [null, ...entries]) {
        await t.test(path + (entry === null ? ' without scripts' : entry + ' with scripts'), async sub => {
          if (entry !== null) {
            if (entry.startsWith('#')) await scripted.goto('about:blank')
            await scripted.goto(url + entry)
            if (entry.startsWith('#')) assert.ok(await scripted.locator(entry).isVisible())
          }
          const result = await exercise(entry === null ? native : scripted, route, entry !== null)
          sub.diagnostic(result.notes + ' notes, ' + result.visits + ' visits, ' + result.downloads + ' downloads')
        })
      }
    } finally {
      await browser.close()
    }
  }
})
