# Unique division and the coefficient field

From the Lean project, compile in dependency order. Use the existing Mathlib package cache.

    mkdir -p .lake/build/lib/lean/Arche/Lessons/Rings
    for name in SideDivisors UniqueDivision DivisionClassification
    do
      lake env lean -j2 -o ".lake/build/lib/lean/Arche/Lessons/Rings/$name.olean" "Arche/Lessons/Rings/$name.lean"
    done

SideDivisors treats associates by mutual divisibility and tests both witnesses explicitly. UniqueDivision models the norm by a function on the ambient type. Its value at zero is arbitrary. Every mathematical comparison either assumes nonzero arguments or admits a separate zero case. The division axiom and the monotonicity axiom concern the same function.

DivisionClassification constructs a subring with the field property, proves evaluation injective by removing the constant term, and obtains surjectivity by descent on the norm. Removing the leading monomial leaves either zero or a lower degree polynomial. The two norm comparisons only use the latter if it is nonzero. The converse uses the degree bound on sums and the criterion already proved. The namespace is Arche.Division.
