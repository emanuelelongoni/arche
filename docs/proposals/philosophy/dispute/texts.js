// All quotations come from the records beside the four readings on "What is not there" (sources.yaml), each with a second reader.
const SRC={
 russell:['Russell, “On Denoting”, Mind 14 (1905)','https://en.wikisource.org/wiki/On_Denoting','Read.'],
 frege:['Frege, “Über Sinn und Bedeutung” (1892), pages 32 to 34','https://archive.org/details/frege_sinn_und_bedeutung','Read, and translated here.'],
 grund:['Frege, Grundgesetze der Arithmetik, volume 1 (1893), section 11','https://archive.org/details/bub_gb_LZ5tAAAAMAAJ','Read.'],
 meinong:['Meinong, “Über Gegenstandstheorie” (1904), page 8','https://archive.org/details/untersuchungenzu00mein','Read, and translated here.'],
 fintel:['von Fintel, “Would You Believe It? The King of France is Back!” (2004)','http://web.mit.edu/fintel/fintel-2004-kof.pdf','Read. We know Strawson’s article of 1950 through this one and the encyclopedia below, and have not found it open.'],
 abr:['Abrusán and Szendrői, “Experimenting with the king of France”, Semantics and Pragmatics 6 (2013), article 10','https://doi.org/10.3765/sp.6.10','Read. The numbers are from table 3. Each is the percentage reported for eight sentences of one kind.'],
 bach:['Bach, “Referentially Used Descriptions”, European Journal of Analytic Philosophy 3 (2007)','https://hrcak.srce.hr/93210','Read. We know Donnellan’s article of 1966 through this one, through Devitt and through the encyclopedia below.'],
 devitt:['Devitt, “Referential Descriptions and Conversational Implicatures”, European Journal of Analytic Philosophy 3 (2007), page 10','https://hrcak.srce.hr/93209','Read.'],
 meinong2:['Meinong, Über die Stellung der Gegenstandstheorie im System der Wissenschaften (1907), page 16','https://archive.org/details/berdiestellungd00meingoog','Read. His answer to Russell.'],
 sep:['Ludlow, “Descriptions”, Stanford Encyclopedia of Philosophy','https://plato.stanford.edu/entries/descriptions/','Read. It reports Russell’s reply of 1957 and Kripke’s article of 1977.']};
const CLAIMS=[
 ['c1','Every sentence is either true or false.','A law of logic, or so it is usually taught.'],
 ['c2','“The king of France is not bald” is the denial of “The king of France is bald”.','When the one is false, the other is true. What else would the word “not” be for?'],
 ['c3','For either sentence to be true, there has to be a king of France.','Somebody has to be there, to be bald or not to be.'],
 ['c4','There is no king of France.','You can look it up.']];
const DOORS={
c1:{name:'Some sentences are neither true nor false',who:'Gottlob Frege, for our everyday language, and Peter Strawson.',
 parts:[
 ['','Think of a name that nobody bears. You understand what is said with it, and still nothing has been said of anybody. Frege’s example is the hero of the Odyssey, who sleeps through his own arrival at home:',
  'The sentence ‘Odysseus was set ashore at Ithaca while sound asleep’ obviously has a sense. But since it is doubtful whether the name ‘Odysseus’ that occurs in it has a reference, it is also doubtful whether the whole sentence has one.','frege','In German: “Der Satz ‚Odysseus wurde tief schlafend in Ithaka ans Land gesetzt‘ hat offenbar einen Sinn. Da es aber zweifelhaft ist, ob der darin vorkommende Name ‚Odysseus‘ eine Bedeutung habe, so ist es damit auch zweifelhaft, ob der ganze Satz eine habe.”'],
 ['','The “reference” of a name is what it stands for. The reference of a sentence is for Frege its being true or its being false. Strawson imagines that somebody tells you in earnest that the king is wise, and asks whether that is true or false:',
  'I think you would be inclined, with some hesitation, to say that you did not do either; that the question of whether his statement was true or false simply did not arise, because there was no such person as the King of France.','fintel','Strawson (1950), quoted by von Fintel, page 273. For Strawson it is strictly not a sentence that is true or false, but what somebody says with it on an occasion.']],
 keep:'You can say that the king is on neither list, and not give him a wig. What was said makes sense, and it misses.',
 cost:'You need a new account of longer sentences. What is “If France has a king, the king of France is bald”? One part of it is neither true nor false. Is the whole?',
 reply:'Most of the answers in the experiment were FALSE. And Russell told a story against Strawson: in some country nobody may hold office who thinks it false that the Ruler of the Universe is wise. Somebody who does not believe in such a ruler, and says that they do not think it false, would be “regarded as a somewhat shifty character”.',
 rs:['abr','sep'],answer:'You might say that people who press FALSE mean “I do not accept this”, and that this does not show that the sentence is false. Then you must explain why far fewer press FALSE when “not” is added.'},
c2:{name:'“Not bald” is not the denial',who:'Bertrand Russell, for one of the two ways in which he hears the sentence.',
 parts:[['','Russell finds three claims in “the king of France is bald”: there is a king, there is no other, and he is bald. Now add “not”. It can go to two places.'],
 ['Only to the last claim.','There is a king, there is no other, and he is not bald. This says that there is a king, so it is false as well. It is not the denial of the first sentence. If you give up the second claim of the list, you hear it like this.'],
 ['To all three together.','It is not so that there is a king, and no other, and that he is bald. This is the denial, and it is true. But it needs no king. If you hear it like this, you give up the third claim of the list, and not the second.',
  'Thus we escape the conclusion that the King of France has a wig.','russell','The end of his answer. His own short form for a sentence with “the”: “one and only one term has the property F, and that one has the property phi”. “Term” is his word for a thing of any kind, and F and phi stand for any two properties, here being king of France and being bald.']],
 keep:'Both sentences are false, since both claim that there is a king, and no law of logic is broken. They look like opposites, and they share a mistake.',
 cost:'“The table is covered with books” claims, on this account, that there is exactly one table. There are very many. So it is false, and with it a great deal of what you say every day.',
 reply:'Strawson objected in 1950 with this very table: somebody who says that does not mean that there is only one table in the world. If the account makes ordinary true sentences false, perhaps it is not an account of “the”.',
 rs:['sep'],answer:'You might say that we speak only of what is around us: the only table here. “Everyone came to the party” is not about everyone in the world either. Then you must say what draws the circle, for example in “I put the book on the book”.'},
c3:{name:'A sentence can be true without a king',who:'Three people who agree on little else.',
 parts:[
 ['Russell: “not” reaches further.','Hear the second sentence as “it is not so that there is one king and that he is bald”. That is true, and it needs no king. This is the other way in which Russell hears it.'],
 ['Frege, in a language made for proofs: put something in his place.','There every name has to stand for something, so one agrees on a thing that it stands for when nothing fits. Say that “the king of France” then stands for the Eiffel Tower. Now each sentence about the king is true or false, by agreement. A program that checks proofs works in this way when it answers that 1 divided by 0 is 0.',
  'In this we have a substitute for the definite article of language.','grund','In German: “Hierin haben wir einen Ersatz für den bestimmten Artikel der Sprache.” Frege’s own agreement is not a tower. He takes, roughly, everything that fits the description together as one object. For the king of France that is an object with nothing in it.'],
 ['Alexius Meinong: one can speak truly of what does not exist.','For him the golden mountain and the round square are things one can speak about, though there are none.',
  'Not only is the much-cited golden mountain made of gold, but the round quadrilateral too is as surely round as it is four-sided.','meinong','In German: “Nicht nur der vielberufene goldene Berg ist von Gold, sondern auch das runde Viereck ist so gewiß rund als es viereckig ist.” In English one usually says “the round square”. What he would have said of this king’s hair we have not found.']],
 keep:'One can calculate and argue about things before one knows that there are any.',
 cost:'It depends on whom you follow. With Meinong you accept a thing that is round and square. With something in his place, an agreement decides what is true of the king, and not a king.',
 reply:'Russell objects to both. Meinong’s objects “are apt to infringe the law of contradiction”, since what is square is not round. And Frege’s agreement “is plainly artificial, and does not give an exact analysis of the matter”.',
 rs:['russell'],as:['meinong2'],answer:'Meinong replied that nobody has ever applied the law of contradiction to anything but the real and the possible. And whoever wants to calculate, and not to describe how we talk, may live well with “artificial”.'},
c4:{name:'Let France have a king again',who:'We know of nobody who went this way.',parts:[],
 keep:'With a king the puzzle is gone: he is bald or he is not, and he is on one of the lists.',
 cost:'Only this puzzle is gone. Take “the whole number whose square is −1 is odd”, and “… is not odd”. No revolution will bring us that number.',
 reply:'The king was only an example. The trouble comes from the word “the”, wherever nothing fits what stands after it.',rs:[],
 answer:'Choose again. This claim is on the list because without it the others do no harm.'},
c5:{name:'The list has left out the speaker',who:'Keith Donnellan asks who is speaking, and about whom.',
 parts:[['','It is carnival. In a corner stands a man in a crown and a cloak with lilies, and his hair is gone. Somebody whispers: “The king of France is bald.” You turn round, and you know who is meant. Used in this way, says Donnellan, such a phrase is',
  'merely a device for getting one’s audience to pick out or think of the thing to be spoken about, a device which may serve its function even if the description is incorrect.','bach','Donnellan (1966), quoted by Bach, page 36. The carnival is our example.']],
 keep:'Something true can perhaps be said with the first sentence though there is no king. Then the third claim fails for some uses of it. The boxes above cannot show this, because they give each sentence one value, whoever is speaking.',
 cost:'“The” seems to have two meanings now, one for describing and one for pointing. And you must say when which is at work.',
 reply:'Saul Kripke answered that nothing here forces us to give the words a second meaning. What the words say is one thing, and what somebody wants to get across with them is another. The whisperer would then have said something false, and told you something true.',
 rs:['sep'],as:['devitt'],answer:'Michael Devitt replied that this is no rare trick, since we use “the” in this way regularly. That, he argues, is strong evidence of a convention, and the convention belongs to the meaning.'}};
const VIEWS=[['c1','Truth can be missing','after Frege and Strawson'],['c2','Three claims in one','after Russell'],['c3','Something in his place','after Frege’s agreement'],['c5','Pointing','after Donnellan']];
// Each answer in its simplest form, in the order of VIEWS. '?' depends on what was agreed, '' says nothing here.
const TESTS=[
 ['The king of France does not exist.','',['–','T','F',''],'Most people find this plainly true. If a sentence about nobody is neither true nor false, it should be neither. If something stands in his place, that thing does exist. Russell can let “not” reach over the whole sentence.'],
 ['If France has a king, the king of France is bald.','',['–','T','T',''],'Here logic counts an “if” with a false first half as true. In the simplest theory of “neither”, one part without a value is enough to spoil the whole. There is a gentler rule: read from left to right, and stop when the first half is false. Then the whole is true.'],
 ['The table is covered with books.','You are in a room with one table, and there are books all over it.',['–','F','?','T'],'There are many tables in the world. So this is hard for every answer that asks for exactly one. Some of Russell’s defenders say that we count only what is around us.'],
 ['The king of France is bald.','At the carnival, about the man in the corner.',['–','F','?','T'],'Only pointing can make this true, and not every form of it does. The others must say that something true was meant, and not said.']];
const PASS=[
 ['By the law of the excluded middle, either ‘A is B’ or ‘A is not B’ must be true.',0],
 ['Hence either ‘the present King of France is bald’ or ‘the present King of France is not bald’ must be true.',1],
 ['Yet if we enumerated the things that are bald, and then the things that are not bald, we should not find the present King of France in either list.',2],
 ['Hegelians, who love a synthesis, will probably conclude that he wears a wig.',3]];
const ROLES=['A general law, taken for granted','What is said to follow from that law','An observation that speaks against that','A joke, and no part of the argument'];
const AGAIN={
 c1:['Is there already a truth about tomorrow’s sea battle?','How many grains make a heap?','What about the sentence that says of itself that it is false?'],
 c2:['“Everybody loves somebody”: how many things can one sentence say?','Does “She wants to marry the richest man in town” say whom she wants?','Is the grammar of a sentence a guide to what it claims?'],
 c3:['Is Sherlock Holmes a detective?','Do numbers exist, if there are truths about them?','May a proof use “the largest number” before we know that there is one?'],
 c4:['Which of the other claims did you want to keep, and why?'],
 c5:['Can you say one thing and mean another, and not be lying?','Does a name reach a person whom you have mistaken for somebody else?','Who is meant by “I”, on a note that was left on a door?']};
