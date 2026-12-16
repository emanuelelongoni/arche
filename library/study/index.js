// Filter the public list on this page. No lesson text, history or URL parameters.
const lookup = document.getElementById('lookup')
const query = lookup.querySelector('input')
const clear = lookup.querySelector('button')
const statusLine = lookup.querySelector('[role=status]')
const browse = document.querySelector('.shelves nav')
const techniques = document.getElementById('methods')
const readings = document.getElementById('readings')

function words(text) {
  return text.toLowerCase().normalize('NFD').replace(/\p{Mark}/gu, '')
    .replace(/\bexercise\b/g, '')
    .match(/[a-z0-9]+(?:\.\w+)*/g) || []
}

// The same links offer technique names with or without scripting.
const methods = new Map(Array.from(techniques.querySelectorAll('a'),
  link => [link.href, words(link.parentElement.textContent)]))

// Match numbers and short edition labels exactly. 3.1 must not find 3.10.
function matches(term, labels) {
  if (term.length <= 2 || /\d|^[ivx]+$/.test(term)) return labels.includes(term)
  return labels.some(label => label.includes(term))
}

// A shared reading can visit several editions. Keep each occurrence together
// so "Roman III" cannot borrow an exercise number from Roman IV.
function references(item, source) {
  const copy = item.cloneNode(true)
  const visits = Array.from(copy.querySelectorAll('data'))
  for (const visit of visits) visit.remove()
  const common = words(copy.textContent).concat(words(item.dataset.alias || ''), methods.get(item.querySelector('a').href) || [])
  return [source, ...visits].map(visit => ({
    book: visit?.value.toLowerCase(),
    labels: common.concat(words(visit?.textContent || ''))
  }))
}

const sections = Array.from(readings.children, section => {
  const title = words(section.querySelector('h3').textContent)
  const source = section.querySelector('p data')
  const rows = Array.from(section.querySelectorAll('li'), item => ({
    item, visits: references(item, source)
  }))
  return { section, title, rows }
})

function filter() {
  const text = query.value.trim()
  const filtering = text !== ''
  // Split an initial edition code once. In L.xB.9 the B belongs to the appendix.
  const terms = words(text.replace(/^([sabflr])\.x?(?=\w)/i, '$1 '))
  // Lower-case “a” can also begin an ordinary question.
  const byBook = /^[sabflr]$/.test(terms[0]) &&
    (!text.startsWith('a') || terms.length === 1 || /\d/.test(terms[1]))
  const book = byBook && terms.shift()
  let count = 0
  for (const { section, title, rows } of sections) {
    for (const { item, visits } of rows) {
      item.hidden = filtering && !visits.some(visit =>
        (book ? visit.book === book : terms.length > 0) &&
        // A book title such as “Chapter 0” is not an exercise reference.
        terms.every(term => matches(term, visit.labels) || ((!book || !/\d/.test(term)) && matches(term, title))))
      if (!item.hidden) count++
    }
    section.hidden = !section.querySelector('li:not([hidden])')
  }
  clear.hidden = !filtering
  browse.hidden = filtering
  statusLine.textContent = count ? count + (count === 1 ? ' reading' : ' readings') :
    'No readings found. Try a topic or clear the search to browse.'
}

query.addEventListener('input', filter)
clear.addEventListener('click', () => {
  query.value = ''
  filter()
  query.focus()
})
lookup.hidden = false
filter()
