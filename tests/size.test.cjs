const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 720 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(3000)
  await page.goto(pathToFileURL('library/study/size.html').href)
  return page
}

const read = page => page.getByRole('main').innerText()
const narrow = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)
const focused = field => field.evaluate(node => node === document.activeElement)

test('try the full subcategory, switch to a familiar route and keep the attempt', async t => {
  const page = await open(t)
  const attempt = page.getByRole('textbox', { name: /prediction/i })
  await attempt.fill('Four pairs. Four arrows?')
  assert.match(await read(page), /f\(a \+ b\)/)
  await page.getByRole('radio', { name: /know group/i }).press('Space')
  assert.doesNotMatch(await read(page), /f\(a \+ b\)/)
  assert.match(await read(page), /Hom\(ℤ, ℤ\)/)
  await page.getByText(/hint 1.*arrows/i).press('Enter')
  assert.equal(await page.evaluate(() => window.find('zero map')), false)
  await page.getByText(/hint 2.*arrows/i).press('Enter')
  await page.getByText(/^compare.*arrows/i).press('Enter')
  assert.match(await read(page), /zero map/)
  assert.match(await read(page), /\(A, B, f\)/)
  await page.getByRole('link', { name: /revisit.*prediction/i }).press('Enter')
  assert.ok(await focused(attempt))
  assert.equal(await attempt.inputValue(), 'Four pairs. Four arrows?')
  assert.ok(await narrow(page))
})

for (const javaScript of [true, false]) {
  test('go directly to the second index hint and identify X before using it, scripts ' + javaScript, async t => {
    const page = await open(t, javaScript)
    const attempt = page.getByRole('textbox', { name: /objection/i })
    await attempt.fill('What are the addresses?')
    await page.getByText(/^second hint.*index/i).press('Enter')
    const visible = await read(page)
    assert.match(visible, /X[^.]*\(i, x\)[^.]*Gᵢ.*?X → ℤ/s)
    assert.doesNotMatch(visible, /d\(j\(d\)\)/)
    assert.equal(await attempt.inputValue(), 'What are the addresses?')
    assert.ok(await narrow(page))
  })

  test('unpack the lift, visit group arrows and return to the size objection, scripts ' + javaScript, async t => {
    const page = await open(t, javaScript)
    const attempt = page.getByRole('textbox', { name: /objection/i })
    await attempt.fill('Can I choose the index first?')
    const popup = page.waitForEvent('popup')
    await page.getByRole('link', { name: /visit.*group/i }).press('Enter')
    const guest = await popup
    await guest.getByRole('heading', { name: /run it backwards/i }).waitFor()
    await guest.close()
    await page.getByRole('link', { name: /resume.*objection/i }).press('Enter')
    assert.ok(await focused(attempt))
    assert.equal(await attempt.inputValue(), 'Can I choose the index first?')
    await page.getByText(/^follow.*lift/i).press('Enter')
    assert.match(await read(page), /↑\(g\(f\(x\)\)\)/)
    await page.getByText(/^first hint.*index/i).press('Enter')
    assert.doesNotMatch(await read(page), /d\(j\(d\)\)/)
    await page.getByText(/^second hint.*index/i).press('Enter')
    if (javaScript) assert.equal(await page.evaluate(() => window.find('d(j(d))')), false)
    await page.getByText(/^test.*index/i).press('Enter')
    assert.match(await read(page), /d\(j\(d\)\)/)
    assert.match(await read(page), /identity arrow/)
    assert.ok(await narrow(page))
  })
}

test('diagnose the category claim separately, then return to the two dots', async t => {
  const page = await open(t)
  const original = page.getByRole('textbox', { name: /prediction/i })
  await original.fill('Try two loops')
  await page.getByRole('link', { name: /try.*categor/i }).press('Enter')
  assert.ok(await focused(page.getByRole('heading', { name: /include itself/i })))
  await page.keyboard.press('Tab')
  const transfer = page.getByRole('textbox', { name: /diagnosis/i })
  assert.ok(await focused(transfer))
  assert.match(await read(page), /functor/i)
  await transfer.fill('Are the endpoints fixed?')
  await page.getByText(/^hint 1.*categor/i).press('Enter')
  assert.equal(await page.evaluate(() => window.find('discrete category')), false)
  await page.getByText(/^hint 2.*categor/i).press('Enter')
  await page.getByText(/^check.*categor/i).press('Enter')
  assert.match(await read(page), /discrete category/)
  assert.match(await read(page), /Cat\(U\)/)
  await page.getByRole('link', { name: /back.*dots/i }).press('Enter')
  assert.ok(await focused(original))
  assert.equal(await transfer.inputValue(), 'Are the endpoints fixed?')
  assert.equal(await original.inputValue(), 'Try two loops')
  assert.ok(await narrow(page))
})

test('inspect the source, counterexamples and exact scope without a private book', async t => {
  const page = await open(t)
  const { readFile } = require('node:fs/promises')
  await page.getByText(/^sources and evidence/i).press('Enter')
  for (const [label, expected] of [
    [/Smith.*map/i, 'S.p056-059.category'],
    [/loop witness/i, 'Arche.GroupSize.loops'],
    [/drawing hints/i, 'grp.homs.homomorphism'],
    [/index hints/i, 'grp.products.eg-functions-into-a-group'],
    [/transfer hints/i, 'cat.size.discrete'],
    [/lift proof/i, 'Arche.GroupSize.liftBox'],
    [/group proof/i, 'Arche.GroupSize.missingGroup'],
    [/group proof/i, 'grp.products.eg-functions-into-a-group'],
    [/category witness/i, 'Arche.GroupSize.missingCategory'],
    [/Lean source/i, 'theorem diagonal'],
    [/replay guide/i, 'group_size.lean'],
  ]) {
    const link = page.getByRole('link', { name: label })
    const body = await readFile(new URL(await link.getAttribute('href'), page.url()), 'utf8')
    assert.ok(body.includes(expected), String(label))
  }
  assert.ok(await narrow(page))
})
