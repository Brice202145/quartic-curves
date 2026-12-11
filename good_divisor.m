first_split_prime:=function(f, d)
  // returns first rational prime coprime to disc which splits completely
  // in  Q(sqrt(c)).
 

  L:=SplittingField(f);
  OL := MaximalOrder(L);
  p := 5;
  while not IsTotallySplit(p,OL) or (d mod p eq 0) do
      p := NextPrime(p);
  end while;
  return p;
end function;

function good_divisor(f)
    P2<x,y,z> := ProjectiveSpace(Rationals(),2);
    C := Curve(P2,[Numerator(Evaluate(Q, [P2.1/P2.3, P2.2/P2.3])*P2.3^4)]);
    phi := iso<C -> C | [x,-y, z],[x,-y, z]>;
G := AutomorphismGroup(C,[phi]);
D,m1 := CurveQuotient(G);
points:=RationalPoints(D: Bound:=1000);
F,m2:=EllipticCurve(D, points[1]);
E, m3 := MinimalModel(F);
Fields := [QuadraticField(d) : d in [-10,-8,-7,-6,-5,-3,-2,-1,2,3,5,7,10]];
ptsE:=RationalPoints(E: Bound:=1000);
for i in [2..#ptsE] do
     P:=ptsE[i];
     if Order(P) eq 0 then     
	 P := Inverse(m3)(P);	
         fp:= P @@ m2;
         preimageofp:=fp @@ m1;
        RationalPoints_on_C:=Points(preimageofp);
	for K in Fields do 
		SK := ChangeRing(preimageofp, K);
		ptsK := Points(SK);
		if #ptsK gt #RationalPoints_on_C then
		      CK := ChangeRing(C, K);
		      points_C:=ptsK;
  for P in points_C do
 if P[2] ne 0 and P[3] ne 0 then
  FC<xC,yC> := FunctionField(C);
  D := Divisor(Decomposition(Divisor(xC))[4][1]);
  pts := Points(C:Bound:=100);
  D0 := Divisor(pts[1]);
  DP := D-2*D0;
  return Decomposition(DP);
  end if;
  end for;	

  ////////////////////////////////////////////////////////////////////////
// FONCTION 1 : TESTER SI UN ELEMENT DE K EST DE LA FORME d*s^2
// AVEC s RATIONNEL NON NUL
////////////////////////////////////////////////////////////////////////

function IsQuadraticSquare(b,d)

Q := Rationals();

if b eq 0 then
return false, _;
end if;

t := b/d;

if not IsCoercible(Q,t) then
return false, _;
end if;

tQ := Q!t;

if not IsSquare(tQ) or tQ eq 0 then
return false, _;
end if;

return true, SquareRoot(tQ);

end function;


////////////////////////////////////////////////////////////////////////
// FONCTION 2 : CONSTRUIRE LES DEUX POINTS D'UNE FIBRE
// DEFINIS SUR K = Q(sqrt(d))
////////////////////////////////////////////////////////////////////////

function QuadraticFibre(C,a,b,d,K)

ok,s := IsQuadraticSquare(b,d);

if not ok then
return false, _;
end if;

CK := ChangeRing(C,K);

alpha := K!s*K.1;

P := CK![K!a,alpha,K!1];
Pbar := CK![K!a,-alpha,K!1];

return true,<P,Pbar>;

end function;


////////////////////////////////////////////////////////////////////////
// FONCTION 3 : CONSTRUCTION DU DIVISEUR D'ORDRE INFINI
////////////////////////////////////////////////////////////////////////

function good_divisor(C,D,m1,m2,E,m3,d)

Q := Rationals();
K<aK> := QuadraticField(d);

// Points rationnels de la courbe quotient
ptsD := RationalPoints(D : Bound:=1000);

// Points sur C definis sur K
CK := ChangeRing(C,K);
ptsCK := Points(CK);

// Changement de corps du morphisme quotient
DK := ChangeRing(D,K);
m1K := ChangeRing(m1,K);

////////////////////////////////////////////////////////////////////
// PARCOURS DES POINTS RATIONNELS DU QUOTIENT
// LE PREMIER POINT SERA UTILISE COMME ORIGINE
////////////////////////////////////////////////////////////////////

for i in [1..#ptsD] do

O0 := ptsD[i];

// Elimination des points a l'infini
if O0[3] eq 0 then
continue;
end if;

// Coordonnees affines sur D
aO := O0[1]/O0[3];
vO := O0[2]/O0[3];

// Recherche de la fibre de O0 sur C_K
// La condition est verifiee par enumeration des points

foundO := false;

for P0 in ptsCK do

if P0[3] eq 0 then
continue;
end if;

// Coordonnees affines
x0 := P0[1]/P0[3];
y0 := P0[2]/P0[3];

// Les coordonnees x0 et y0^2 doivent etre rationnelles
if not IsCoercible(Q,x0) then
continue;
end if;

if not IsCoercible(Q,y0^2) then
continue;
end if;

if y0 eq 0 then
continue;
end if;

// La coordonnee y doit etre non rationnelle
if IsCoercible(Q,y0) then
continue;
end if;

// Construction du conjugue
P0bar := CK![x0,-y0,1];

// Verification de la fibre quotient
if m1K(P0) ne DK!O0 then
continue;
end if;

if m1K(P0bar) ne DK!O0 then
continue;
end if;

foundO := true;
break;

end for;

if not foundO then
continue;
end if;

//////////////////////////////////////////////////////////////////
// TRANSPORT DE O0 SUR LE MODELE ELLIPTIQUE MINIMAL
//////////////////////////////////////////////////////////////////

OF := m2(O0);
OE := OF @@ m3;

//////////////////////////////////////////////////////////////////
// RECHERCHE D'UN SECOND POINT Q0
//////////////////////////////////////////////////////////////////

for j in [1..#ptsD] do

if i eq j then
continue;
end if;

Q0 := ptsD[j];

if Q0[3] eq 0 then
continue;
end if;

QF := m2(Q0);
QE := QF @@ m3;

// Condition de non-torsion
if Order(QE-OE) ne 0 then
continue;
end if;

//////////////////////////////////////////////////////////////////
// RECHERCHE DE LA FIBRE DE Q0 SUR C_K
//////////////////////////////////////////////////////////////////

foundQ := false;

for P in ptsCK do

if P[3] eq 0 then
continue;
end if;

xP := P[1]/P[3];
yP := P[2]/P[3];

if not IsCoercible(Q,xP) then
continue;
end if;

if not IsCoercible(Q,yP^2) then
continue;
end if;

if yP eq 0 then
continue;
end if;

if IsCoercible(Q,yP) then
continue;
end if;

Pbar := CK![xP,-yP,1];

// Verification que P et Pbar appartiennent
// a la fibre de Q0

if m1K(P) ne DK!Q0 then
continue;
end if;

if m1K(Pbar) ne DK!Q0 then
continue;
end if;

foundQ := true;
break;

end for;

if not foundQ then
continue;
end if;

//////////////////////////////////////////////////////////////////
// CONSTRUCTION DU DIVISEUR
//////////////////////////////////////////////////////////////////

Delta :=
Divisor(P)
+ Divisor(Pbar)
- Divisor(P0)
- Divisor(P0bar);

//////////////////////////////////////////////////////////////////
// RETOUR DU RESULTAT
//////////////////////////////////////////////////////////////////

return true,
<Delta,P,Pbar,P0,P0bar,Q0,O0,QE,OE>;

end for;










////////////////////////////////////////////////////////////
// RECHERCHE D'UN PREMIER QUI SE DECOMPOSE COMPLETEMENT
////////////////////////////////////////////////////////////

first_split_prime := function(f, d)

    L := SplittingField(f);
    OL := MaximalOrder(L);

    p := 5;

    while not IsTotallySplit(p, OL) or d mod p eq 0 do
        p := NextPrime(p);
    end while;

    return p;

end function;


////////////////////////////////////////////////////////////
// CONSTRUCTION DU DIVISEUR RATIONNEL
// DE DEGRE ZERO ET D'ORDRE INFINI
////////////////////////////////////////////////////////////

good_divisor := function(Q)

    ////////////////////////////////////////////////////////
    // 1. CONSTRUCTION DE LA COURBE C
    ////////////////////////////////////////////////////////

    P2<x,y,z> := ProjectiveSpace(Rationals(), 2);

    C := Curve(P2, [
        Numerator(
            Evaluate(Q, [P2.1/P2.3, P2.2/P2.3])
            * P2.3^4
        )
    ]);

    ////////////////////////////////////////////////////////
    // 2. INVOLUTION
    ////////////////////////////////////////////////////////

    phi := iso<C -> C | [x,-y,z], [x,-y,z]>;

    G := AutomorphismGroup(C, [phi]);

    ////////////////////////////////////////////////////////
    // 3. COURBE QUOTIENT
    ////////////////////////////////////////////////////////

    D, m1 := CurveQuotient(G);

    points := RationalPoints(D : Bound := 1000);

    ////////////////////////////////////////////////////////
    // 4. COURBE ELLIPTIQUE
    ////////////////////////////////////////////////////////

    F, m2 := EllipticCurve(D, points[1]);

    E, m3 := MinimalModel(F);

    O := points[1];

    ////////////////////////////////////////////////////////
    // 5. EXTENSIONS QUADRATIQUES
    ////////////////////////////////////////////////////////

    Fields := [
        QuadraticField(d)
        : d in [-10,-8,-7,-6,-5,-3,-2,-1,
                 2,3,5,7,10]
    ];

    ////////////////////////////////////////////////////////
    // 6. POINTS RATIONNELS SUR E
    ////////////////////////////////////////////////////////

    ptsE := RationalPoints(E : Bound := 1000);

    for i in [2..#ptsE] do

        QE := ptsE[i];

        if Order(QE) eq 0 then

            //////////////////////////////////////////////////
            // 7. RETOUR SUR LA COURBE QUOTIENT
            //////////////////////////////////////////////////

            QD := Inverse(m3)(QE);

            //////////////////////////////////////////////////
            // 8. FIBRE DU POINT Q
            //////////////////////////////////////////////////

             fp:= QD @@ m2;
			fibreQ:=fp @@ m1;

            //////////////////////////////////////////////////
            // 9. FIBRE DU POINT ORIGINE O
            //////////////////////////////////////////////////

            fibreO := O @@ m1;

            //////////////////////////////////////////////////
            // 10. RECHERCHE DES EXTENSIONS DE DEFINITION
            //////////////////////////////////////////////////

            for K in Fields do

                CK := ChangeRing(C, K);

                fqK := ChangeRing(fibreQ, K);
                foK := ChangeRing(fibreO, K);

                pointsQ := Points(fqK);
                pointsO := Points(foK);

                //////////////////////////////////////////////////
                // 11. VERIFICATION DES FIBRES
                //////////////////////////////////////////////////

                if #pointsQ eq 2 and #pointsO eq 2 then

                    //////////////////////////////////////////////////
                    // 12. CONSTRUCTION DU DIVISEUR
                    //////////////////////////////////////////////////

                    P := pointsQ[1];
                    Ps := pointsQ[2];

                    P0 := pointsO[1];
                    P0s := pointsO[2];

                    Delta :=
                        Divisor(Place(P))
                        + Divisor(Place(Ps))
                        - Divisor(Place(P0))
                        - Divisor(Place(P0s));
			// Construction de la jacobienne
                      J := Jacobian(C);

                  // Calcul de la classe du diviseur
                     clDelta := J ! Delta;

                      print "Classe du diviseur :";
                      clDelta;

                    //////////////////////////////////////////////////
                    // 13. VERIFICATION DU DEGRE
                    //////////////////////////////////////////////////

                    if Degree(Delta) eq 0 then

                        print "Point d'ordre infini :", QE;
                        print "Corps de definition :", K;
                        print "Diviseur construit :", Delta;
                        print "Degre du diviseur :", Degree(Delta);

                        return Delta;

                    end if;

                end if;

            end for;

        end if;

    end for;

    return "Aucun diviseur trouve";

end function;

#####  Q<x,y> := PolynomialRing(Rationals(), 2);
Q:=6*x^4 - x^2*y^2 + 2*x^2 - 2*x*y^2 + 4*x + y^4 -3*y^2 + 2;
 good_divisor(Q);
end for;

return false,<>;

end function;
		end if;
	end for;
        end if;
        end for;
  end function;
