# Polynomial factorisation and transfer

Original exposition for #465. Roman, Ring Theory (2022), physical pages 150, 152, 156–159 and 180. The index records formula comparisons. The proof of existence uses strong induction on degree after removal of content. Primality uses relative contents for constants and descent for nonconstant polynomials.

GaussTransfer.lean states the preceding ticket’s fractional content results as explicit ContentData inputs. The separate composition check constructs these inputs using FractionContent.lean from #464. TransferExamples.lean contains the linear, quadratic and cubic checks over the integers and rationals.
