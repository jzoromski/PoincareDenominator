newPackage(
    "PoincareDenominator",
    Version => "1.0",
    Date => "March, 2024",
    Authors => {{Name => "Jacob Zoromski", Email => "jzoromsk@nd.edu"}},
    Headline => "Computes Denominator of Poincare Series for Monomial Ideals",
    PackageExports => {"Posets","SchurRings"},
    DebuggingMode => false
    )

export {
    "poincareDenom",
    "MIDenom"
}

---------CODE SECTION---------

--merge a block (set) with a list of blocks for the intersection space
mergeBlock = (L,B) -> (
    intersecting := select(L, A -> #(A*B) > 0);
    if #intersecting > 0 then newBlock := sum intersecting + B else newBlock = B;
    toList( set flatten{L,newBlock} - set(intersecting))
    )

--merge two lists of blocks
mergeLists = (L,M) -> (
    mergedLists := M;
    for i from 0 to #L-1 do (
	mergedLists = mergeBlock(mergedLists,L#i);
	);
    mergedLists
    )

--merge all blocks in a list
mergeList = (L) -> (
    mergeLists(drop(L,1),{first L})
    )

superMerge = (L) -> (
    allmerges := unique apply(drop(subsets L,1), h -> mergeList(h))
    )

--relation maps for subspace arrangement
mergeInclusions = (L) -> (
    flatten for i from 0 to #L - 1 list for j to #L - 1 list
        if all(L_i, S -> any(L_j, T -> isSubset(S,T))) then {L_i, L_j} else continue
    )

--converts a monomial to the set of indices in its support
monToSet = (m) -> (
    exponent := flatten(exponents(m))#0;
    set select(0..(numgens ring m)-1, i -> exponent#i > 0)
    )

--converts a (squarefree) monomial ideal into the list of atoms of its subspace arrangement
idealToAtoms = (I) -> (
    apply(flatten entries gens I, m -> monToSet(m))
    )

--subspace lattice associated to a set of supspaces where coordinates are set equal to each other
--e.g. set{0,1} corresponds to subspace where the 0th and 1st coordinate are equal.
subspaceArrangement = (A) -> (
    G := superMerge(A);
    rel := mergeInclusions(G);
    if isSubset(set{{}},set(G)) then poset(G,rel) else adjoinMin(poset(G,rel),{})
    )

--multigraded coefficient corresponding to a set from a subspace arrangement
multiCoeff = (S,H) -> (
    atoms := select(keys H, A -> any(S, B -> isSubset(A,B)));
    lcm(apply(atoms, a -> H#a))
    )

--Generating function of reduced homology of a poset P  with variable in poly ring A
generatingFunction = (P,A) -> (
    H := prune HH(orderComplex(P));
    sum toList(apply(0..#H-3, i -> (rank H#i)*(A_0)^i))
    )

--Summand of Berglund's denominator equation  corresponding to an element of the subspace arrangement
--S is the element of the poset P. A is the ring where coefficients are taken from
denomSummand = (S,P,A,H) -> (
    I := openInterval(P,{},S);
    if #(I_*) == 0 then return (-1*(H#(S#0))_A)*(A_0)^2;
    G := generatingFunction(I,A);
    ((multiCoeff(S,H))_A)*G*(-1*A_0)^(2 + #S)
    )

denomSummandMI = (S,P,A) -> (
    I := openInterval(P,{},S);
    if #(I_*) == 0 then return ((-1*(S#0))_A)*(A_0)^2;
    G := generatingFunction(I,A);
    ((product(S))_A)*G*(-1*A_0)^(2 + #S)
    )

--compute the multigraded poincare series denominator of a monomial ideal I
poincareDenom = method()
poincareDenom (MonomialIdeal) := RingElement => (I) -> (
    H := makeHash(I);
    LAI := subspaceArrangement(keys H);
    G := LAI_*;
    z := symbol z;
    A := (ring I)[z];
    1 + sum apply(toList(set(G)-set({{}})), S -> denomSummand(S,LAI,A,H))
    )

--Create a hash table associated to each generator of a monomial ideal I the set 
--corresponding to the non-zero elements of the support of the squarefree monomial 
--associated to the generator in its polarization
makeHash = (I) -> (
    gen := flatten entries gens I;
    polGen := flatten entries gens polarize I;
    hashTable toList apply(0..#gen-1, i -> {monToSet(polGen#i),gen#i})
    )

--cartesian product of two sets as a list
cartProd = (A,B) -> (
    apply(A**B, pair -> toList pair)
    )

--cartesian product of a list of lists
multiProd = (L) -> (
    prod := (L#0)**(L#1);
    for i from 2 to #L-1 do prod = prod**(L#i);
    apply(prod, A -> toList deepSplice A)
    )

--sort the keys of H (which are sets) by decreasing cardinality
sortKeys = (H) -> (
    sizes := apply(keys H, k -> {k,#k});
    A := apply(reverse toList(0..max(apply(keys H, k -> #k))), i -> select(sizes, p -> p#1 == i));
    apply(flatten A, A -> A#0)
    )

--given a partition of {0..n-1} produce the cartesian product of the sets associated to the keys in the partition
mergeKey = (S,P,H) -> (
    H#S = append(H#S, multiProd(apply(P, A -> H#A)));
    )

--make all partitions nontrivial parititons of a set S
makePartitions = (S) -> (
    m := #S;
    P := apply(partitions(m), p -> toList p);
    apply(drop(flatten apply(P, p -> partitions(S,p)),1), s -> toList s)
    )

-- make the hash table for MI
-- input hash table for lcm lattice
mergeKeys = (H) -> (
    sortedKeys := sortKeys(H);
    apply(sortKeys(H), S -> apply(makePartitions(S), P -> mergeKey(S,P,H)));
    apply(keys H, k -> H#k = flatten(H#k));
    )

--make hash table for MI
MIHash = (I) -> (
    LCM := lcmLattice(I);
    n := numgens(ring I);
    G := LCM_*;
    H := new MutableHashTable from apply(drop(subsets(set(0..(n-1))),1), A -> {A, select(G, u -> monToSet(u) === A)});
    mergeKeys(H);
    H
    )

--MI as a poset
MI = (I) -> (
    G := apply(flatten values MIHash(I), g -> if class(g) === List then g else {g});
    rel := flatten for i from 0 to #G - 1 list for j to #G - 1 list
        if all(G_i, u -> any(G_j, v -> v%u == 0)) then {G_i, G_j} else continue;
    adjoinMin(poset(G,rel),{})
    )    

--compute the poincare denominator using MI
MIDenom = method()
MIDenom (MonomialIdeal) := RingElement => (I) -> (
    M := MI(I);
    G := M_*;
    z := symbol z;
    A := (ring I)[z];
    1 + sum apply(drop(G,-1), S -> denomSummandMI(S,M,A))
    )   

-----------------------------------------------------------------------------------------------------------------------------------------------------------------
beginDocumentation()
 
TEST ///

///

end--


--------------------Dissertation starts here
restart
needsPackage "PoincareDenominator"

n = 4;
S = QQ[x_1..x_n, Degrees => unique permutations ({1} | toList(n-1:0))];
J = monomialIdeal(x_1*x_3,x_1*x_4,x_2*x_3,x_2*x_4);
netList terms poincareDenom(J)
netList terms MIDenom(J)

n = 3;
S = QQ[x_1..x_n, Degrees => unique permutations ({1} | toList(n-1:0))];
I = monomialIdeal(x_1^2,x_1*x_2^2,x_2*x_3^3);
netList terms poincareDenom(I)

I = monomialIdeal(apply(unique permutations {2,1,0}, e -> S_e));
netList terms poincareDenom(I)

n = 4;
S = QQ[x_1..x_n, Degrees => unique permutations ({1} | toList(n-1:0))];
I = monomialIdeal(apply(unique permutations {2,1,0,0}, e -> S_e));
poincareDenom(I)

I' = monomialIdeal(apply(unique permutations {2,0,0,0}, e -> S_e)) + monomialIdeal(x_1*x_2*x_3*x_4);
poincareDenom(I')

n = 5;
S = QQ[x_1..x_n, Degrees => unique permutations ({1} | toList(n-1:0))];
K = monomialIdeal(x_1*x_2^2,x_3*x_4^2,x_5^3,x_1*x_2*x_3*x_4,x_4^2*x_5^2,x_2^2*x_5^2,x_1*x_3*x_5,x_2^2*x_4^2*x_5)
poincareDenom(K)

