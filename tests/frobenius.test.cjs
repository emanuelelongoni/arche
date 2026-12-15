const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function openQuestion(t, javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 720 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(2500)
  await page.goto(pathToFileURL('library/study/frobenius.html').href)
  return page
}

const read = page => page.getByRole('main').innerText()
const narrow = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)
const focused = element => element.evaluate(field => field === document.activeElement)

test('a prediction about a cube survives hints and the missing cubic detour', async t => {
  const page = await openQuestion(t)
  const prediction = page.getByRole('textbox', { name: /prediction/i })
  await prediction.fill('Would I need an integer k with 3k = 1?')
  assert.match(await read(page), /σ³/)
  await page.getByText(/hint 1.*cube/i).press('Enter')
  assert.match(await read(page), /K\(4\)/)
  assert.doesNotMatch(await read(page), /K\(3\)/)
  await page.getByText(/hint 2.*cube/i).press('Enter')
  assert.match(await read(page), /K\(3\)/)
  assert.equal(await page.evaluate(() => window.find('no cube root')), false)
  const popup = page.waitForEvent('popup')
  await page.getByRole('link', { name: /missing cubic/i }).press('Enter')
  const field = await popup
  await field.getByRole('heading', { name: /eight elements/i }).waitFor()
  await field.close()
  await page.getByRole('link', { name: /resume.*prediction/i }).press('Enter')
  assert.ok(await focused(prediction))
  assert.equal(await prediction.inputValue(), 'Would I need an integer k with 3k = 1?')
  assert.ok(await narrow(page))
})

test('the two inverse assignments come with their formal construction', async t => {
  const page = await openQuestion(t)
  await page.getByText(/assemble.*automorphism/i).press('Enter')
  assert.match(await read(page), /K\(2\).*K\(4\)/s)
  assert.match(await read(page), /common stage/i)
  assert.match(await read(page), /negative|negat(e|ing)/i)
  assert.match(await read(page), /composition/i)
  const { readFile } = require('node:fs/promises')
  const link = page.getByRole('link', { name: /Lean construction/i })
  const lean = await readFile(new URL(await link.getAttribute('href'), page.url()), 'utf8')
  assert.match(lean, /def comparison/)
  assert.ok(await narrow(page))
})

test('a reader skipping the introduction can distinguish the two topologies and both directions', async t => {
  const page = await openQuestion(t)
  await page.getByRole('radio', { name: /know the finite/i }).press('Space')
  assert.doesNotMatch(await read(page), /their product/i)
  assert.match(await read(page), /d ∣ e/i)
  await page.getByText(/finite observations/i).press('Enter')
  const proof = await read(page)
  assert.match(proof, /Krull/)
  assert.match(proof, /discrete/)
  assert.match(proof, /record.*continuous/is)
  assert.match(proof, /assembl.*continuous/is)
  assert.match(proof, /dense/)
  assert.match(proof, /fixed field/i)
  assert.doesNotMatch(proof, /no cube root/)
  assert.ok(await narrow(page))
})

for (const javaScript of [true, false]) {
  test('the cube and the restriction test separate the towers, scripts ' + javaScript, async t => {
    const page = await openQuestion(t, javaScript)
    await page.getByText(/answer.*cube question/i).press('Enter')
    const answer = await read(page)
    assert.match(answer, /no cube root/i)
    assert.match(answer, /3k/)
    assert.match(answer, /2-adic/i)
    assert.match(answer, /profinite integers/i)
    assert.match(answer, /extension/i)
    assert.match(answer, /factorial/i)
    assert.ok(await narrow(page))
  })
}

for (const javaScript of [true, false]) {
  test('a fresh pair of powers remains open across a residue detour, scripts ' + javaScript, async t => {
    const page = await openQuestion(t, javaScript)
    const practice = page.getByRole('textbox', { name: /test of the pair/i })
    await practice.fill('What happens at degree 16?')
    const popup = page.waitForEvent('popup')
    await page.getByRole('link', { name: /compatible residues/i }).press('Enter')
    const residues = await popup
    await residues.getByRole('heading', { name: /every pile size/i }).waitFor()
    await residues.close()
    await page.getByRole('link', { name: /resume.*pair/i }).press('Enter')
    assert.ok(await focused(practice))
    assert.equal(await practice.inputValue(), 'What happens at degree 16?')
    await page.getByText(/hint 1.*pair/i).press('Enter')
    await page.getByText(/hint 2.*pair/i).press('Enter')
    assert.doesNotMatch(await read(page), /33/)
    await page.getByText(/check.*pair/i).press('Enter')
    assert.match(await read(page), /33/)
    assert.match(await read(page), /K\(16\)/)
    assert.doesNotMatch(await read(page), /no cube root/)
    assert.ok(await narrow(page))
  })
}

test('a reader can inspect the finite theorem and the arguments independently of the books', async t => {
  const page = await openQuestion(t)
  const { readFile } = require('node:fs/promises')
  await page.getByText(/sources and proofs/i).press('Enter')
  for (const [label, expected] of [
    [/Roman.*11.13/, 'F.p208-211.frobenius'],
    [/Roman.*11.19/, 'F.x11.19.answer'],
    [/Aluffi.*1.19/, 'A.xVIII.1.19'],
    [/Aluffi.*1.20/, 'A.xVIII.1.20'],
    [/group law/i, 'Arche.Frobenius.Tower.comparison'],
    [/continuity/i, 'Arche.Frobenius.Tower.homeomorphism'],
    [/density/i, 'Arche.Frobenius.Tower.dense'],
    [/fixed field/i, 'Arche.Frobenius.Tower.fixedField'],
    [/cube solution/i, 'Arche.Frobenius.answer'],
    [/pair solution/i, 'Arche.Frobenius.practice'],
    [/replay guide/i, 'frobenius.lean'],
  ]) {
    const link = page.getByRole('link', { name: label })
    const body = await readFile(new URL(await link.getAttribute('href'), page.url()), 'utf8')
    assert.ok(body.includes(expected), String(label))
  }
  assert.ok(await narrow(page))
})

async function linkedAtom(page, label) {
  const { execFileSync } = require('node:child_process')
  const { fileURLToPath } = require('node:url')
  const link = page.getByRole('link', { name: label })
  const file = fileURLToPath(new URL(await link.getAttribute('href'), page.url()))
  return JSON.parse(execFileSync('python3', ['-c',
    'import json, sys, yaml; print(json.dumps(yaml.safe_load(open(sys.argv[1]))))', file],
    { encoding: 'utf8' }))
}

test('prerequisite links identify why Frobenius belongs to the group fixing the scalars', async t => {
  const page = await openQuestion(t)
  await page.getByText(/sources and proofs/i).press('Enter')
  const proof = await linkedAtom(page, /fixed field/i)
  for (const [atom, capability] of [
    ['fld.frobenius.algebraic', 'apply'], ['fld.frobenius.context', 'read'],
  ]) assert.ok(proof.requires.some(edge => edge.atom === atom && edge.capability === capability))
})

test('the pair uses elementary exponent laws as prerequisites for the hint and solution', async t => {
  const page = await openQuestion(t)
  await page.getByText(/sources and proofs/i).press('Enter')
  const prompt = await linkedAtom(page, /pair problem/i)
  const powers = 'grp.foundations.laws-of-exponents'
  assert.ok(prompt.task.hintRequires[1].includes(powers))
  assert.ok(!prompt.task.hintRequires[1].includes('fld.frobenius.group'))
  for (const label of [/pair solution/i, /group law/i]) {
    const argument = await linkedAtom(page, label)
    assert.ok(argument.requires.some(edge => edge.atom === powers && edge.capability === 'apply'))
  }
})

test('the topology prerequisites distinguish naming the spaces from proving continuity', async t => {
  const page = await openQuestion(t)
  await page.getByText(/sources and proofs/i).press('Enter')
  const towers = await linkedAtom(page, /two towers/i)
  assert.ok(towers.requires.some(edge =>
    edge.atom === 'fld.frobenius.topologies' && edge.capability === 'read'))
  const proof = await linkedAtom(page, /continuity/i)
  const product = await linkedAtom(page, /indexed product/i)
  assert.match(product.body, /arbitrary|any index/i)
  for (const id of ['top.limits.quoted-subspace', product.id]) {
    assert.ok(proof.requires.some(edge => edge.atom === id && edge.capability === 'apply'))
  }
})

test('division by three works on arbitrary targets before comparing groups', async t => {
  const page = await openQuestion(t)
  await page.getByText(/answer.*cube question/i).press('Enter')
  assert.match(await read(page), /3\(ba\) = \(3b\)a = a/)
  assert.match(await read(page), /every automorphism of U/i)
  await page.getByText(/sources and proofs/i).press('Enter')
  const family = await linkedAtom(page, /division.*family/i)
  const group = await linkedAtom(page, /every cube target/i)
  assert.equal(family.lean.declaration, 'Arche.Frobenius.divideFamily')
  assert.equal(group.lean.declaration, 'Arche.Frobenius.cubeRootOf')
  assert.ok(await narrow(page))
})
