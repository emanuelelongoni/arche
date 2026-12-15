const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function study(t, javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 720 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(3000)
  await page.goto(pathToFileURL('library/study/one-probe.html').href)
  return page
}

test('try the one-point proposal, compare sets and groups, and return to the same prediction', async t => {
  const page = await study(t)
  const read = () => page.getByRole('main').innerText()
  const prediction = page.getByRole('textbox', { name: /prediction/i })
  await prediction.fill('One element should be enough.')
  assert.equal(await page.evaluate(() => window.find('parity')), false)
  await page.getByText(/hint 1.*point/i).press('Enter')
  assert.doesNotMatch(await read(), /\(1, 0\)/)
  await page.getByText(/hint 2.*point/i).press('Enter')
  await page.getByText(/test the proposal/i).press('Enter')
  await page.getByText(/\(1, 0\)/).first().waitFor()
  assert.match(await read(), /identity map/i)
  assert.match(await read(), /singleton/i)
  await page.getByRole('link', { name: /return.*prediction/i }).press('Enter')
  assert.equal(await prediction.inputValue(), 'One element should be enough.')
  assert.equal(await prediction.evaluate(box => box === document.activeElement), true)
})

test('use the integer source, inspect each inverse law and recover the original exercise', async t => {
  const page = await study(t)
  const read = () => page.getByRole('main').innerText()
  await page.getByRole('radio', { name: /know.*product property/i }).check()
  assert.doesNotMatch(await read(), /zip.*together/i)
  assert.match(await read(), /every.*group S/i)
  const proof = page.getByRole('textbox', { name: /argument/i })
  await proof.fill('Can uniqueness at one source already give injectivity?')
  assert.equal(await page.evaluate(() => window.find('kernel')), false)
  await page.getByText(/hint 1.*generator/i).press('Enter')
  assert.doesNotMatch(await read(), /θ\(r\(/)
  await page.getByText(/hint 2.*rows/i).press('Enter')
  await page.getByText(/hint 3.*multiply/i).press('Enter')
  await page.getByText(/prove.*integer/i).press('Enter')
  await page.getByRole('heading', { name: /every source/i }).waitFor()
  assert.match(await read(), /parity/i)
  assert.match(await read(), /r\(zw\) = r\(z\)r\(w\)/)
  assert.match(await read(), /r\(θ\(x\)\) = x/)
  assert.match(await read(), /θ\(r\(z\)\) = z/)
  assert.doesNotMatch(await read(), /kernel/i)
  await page.getByText(/compare.*exercise/i).press('Enter')
  await page.getByText(/kernel/i).first().waitFor()
  assert.match(await read(), /inclusion/i)
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
  await page.getByRole('link', { name: /return.*argument/i }).press('Enter')
  assert.equal(await proof.inputValue(), 'Can uniqueness at one source already give injectivity?')
  assert.equal(await proof.evaluate(box => box === document.activeElement), true)
})

test('solve the mixed readings independently of the earlier disclosures, even without scripts', async t => {
  const page = await study(t, false)
  const read = () => page.getByRole('main').innerText()
  const attempt = page.getByRole('textbox', { name: /mixed readings/i })
  await attempt.fill('Check whether the second reading preserves multiplication.')
  await page.getByText(/hint 1.*middle/i).press('Enter')
  assert.doesNotMatch(await read(), /g⁻¹h/)
  await page.getByText(/hint 2.*recover/i).press('Enter')
  await page.getByText(/solve.*mixed/i).press('Enter')
  await page.getByText(/g⁻¹h/).first().waitFor()
  assert.match(await read(), /abelian/i)
  assert.doesNotMatch(await read(), /kernel/i)
  await page.getByRole('link', { name: /return.*mixed/i }).press('Enter')
  assert.equal(await attempt.evaluate(box => box === document.activeElement), true)
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
})

test('the fixture links to the group proof on demand and keeps the original prediction', async t => {
  const page = await study(t)
  await page.goto(pathToFileURL('library/study/product-test.html').href)
  const prediction = page.getByRole('textbox', { name: /prediction/i })
  await prediction.fill('Does the source let me choose where 1 goes?')
  const sources = page.getByText(/sources and scope/i)
  assert.equal(await page.evaluate(() => window.find('group proof')), false)
  await sources.press('Enter')
  await page.getByRole('link', { name: /group proof/i }).waitFor()
  const opened = page.waitForEvent('popup')
  await page.getByRole('link', { name: /group proof/i }).press('Enter')
  const proof = await opened
  await proof.getByRole('heading', { name: /one group detect/i }).waitFor()
  await proof.getByText(/prove.*integer/i).press('Enter')
  await proof.getByRole('heading', { name: /every source/i }).waitFor()
  await proof.close()
  assert.equal(await prediction.inputValue(), 'Does the source let me choose where 1 goes?')
  await sources.press('Enter')
  assert.equal(await page.evaluate(() => window.find('group proof')), false)
  assert.equal(await page.evaluate(() => window.find('integers')), false)
})

test('the evidence drawer distinguishes the kernel solution, the new proof and both retests', async t => {
  const page = await study(t)
  const { readFile } = require('node:fs/promises')
  const sources = page.getByText(/sources and evidence/i)
  await sources.press('Enter')
  for (const [label, expected] of [
    [/singleton proof/i, 'Arche.OneProbe.singletonTest'],
    [/group witness/i, 'Arche.OneProbe.missedRow'],
    [/evaluation proof/i, 'Arche.OneProbe.evaluation'],
    [/integer proof/i, 'Arche.OneProbe.oneSourceIff'],
    [/mixed solution/i, 'Arche.OneProbe.mixedReadings'],
    [/kernel solution/i, 'x.grp.products.direct-product.11.solution'],
    [/Smith.*map/i, 'S.p116-119.q01'],
    [/lean source/i, 'theorem inverseMap']
  ]) {
    const link = page.getByRole('link', { name: label })
    const body = await readFile(new URL(await link.getAttribute('href'), page.url()), 'utf8')
    assert.ok(body.includes(expected), String(label))
  }
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
  await sources.press('Enter')
  assert.equal(await page.evaluate(() => window.find('kernel solution')), false)
})

test('exercise 11 explains where the quoted facts enter even if both reminders are skipped', async t => {
  const page = await study(t)
  const read = () => page.getByRole('main').innerText()
  await page.goto(pathToFileURL('library/study/one-probe.html').href + '#exercise-11')
  await page.waitForLoadState('load')
  const note = page.getByText(/start with homomorphisms.*subgroups/i)
  assert.ok(await note.evaluate(el => el.getBoundingClientRect().top >= 0 &&
    el.getBoundingClientRect().bottom <= innerHeight), 'the standalone link starts at the exercise')
  assert.match(await read(), /exercise 11.*subgroups.*coordinatewise multiplication.*reminders.*q₁/is)
  assert.equal(await page.evaluate(() => window.find('kernel')), false)
  await page.getByText(/compare.*exercise/i).press('Enter')
  assert.match(await read(), /kernel.*subgroup.*source.*inclusion/is)
  assert.match(await read(), /trivial.kernel.*injective.*surjectivity.*m\s*\+\s*n/is)
  const { readFile } = require('node:fs/promises')
  const link = page.getByRole('link', { name: /injectivity certificate/i })
  const lean = await readFile(new URL(await link.getAttribute('href'), page.url()), 'utf8')
  assert.match(lean, /def kernelBySubgroupTest/)
  assert.match(lean, /theorem homInjectiveIffTrivialKernelByCollision/)
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
})
