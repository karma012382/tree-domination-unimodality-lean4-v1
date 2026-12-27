import TreeGap.Dual
set_option genInjectivity false
set_option genCtorIdx false
namespace TreeGap
open Duality
structure Key where
  n : Nat
  a : Nat
  j : Nat

def screen (n a j : Nat) : Bool :=
  let c := 2*j-(n+1)
  let t := n+1-j
  let r := c+j-2*a
  Nat.ble 2 a && Nat.ble (2*a+9) n && Nat.ble n (2*a+18) &&
  Nat.ble (a+2) j && Nat.ble (j+1) n && Nat.ble 3 c &&
  Nat.ble 4 r && Nat.ble (r+1) 18 && Nat.ble (3*t+1) (r*(18-r))

def window (v : Key) := Nat.ble 40 v.n && Nat.ble v.n 77 && screen v.n v.a v.j

abbrev F := Form 262144
abbrev C := Column 262144
def row (tag i x : Nat) : F := atom (8192*tag + 64*i + x)
def ge (tag i x : Nat) : C := (row tag i x,zeroF)
def eqR (tag i x : Nat) : C := (row tag i x,row (tag+16) i x)
def nilC : C := (zeroF,zeroF)
def addC (u v : C) : C := (plus u.1 v.1,plus u.2 v.2)
def flipC (v : C) : C := (v.2,v.1)
def mulC (k : Nat) (v : C) : C := (times k v.1,times k v.2)
def diffC (k l : Nat) (v : C) : C := addC (mulC k v) (flipC (mulC l v))
def whenC (b : Bool) (v : C) := bif b then v else nilC
infixl:65 " +: " => addC
infixr:70 " *: " => mulC

def sums (n : Nat) (f : Nat → F) : F :=
  ⟨fun w => nsum (fun k => (f k).run w) n, fun w => by
    rw [nsum_congr (fun r _ => nsum_mul_left (w r) _ n),nsum_swap]
    exact nsum_congr (fun k _ => (f k).spec w)⟩
def eager {α : Type} (v : Nat) (f : Nat → α) : α :=
  Nat.casesOn v (f 0) (fun j => f (j+1))
def span0 (tag i lo hi : Nat) : C :=
  (sums (hi-lo) (fun k => row tag i (lo+k)),zeroF)
def spanR (tag i lo hi : Nat) : C :=
  eager i fun u => eager lo fun l => eager hi fun h => span0 tag u l h
def xs (a i : Nat) := 2*a-i
def xe (a i : Nat) := Nat.min i (2*a+18-i)
def lowX (n a i : Nat) :=
  Nat.max (xs a i) (bif Nat.ble (2*(n+1-i)) i then 0 else 1)

def caps0 (a i up dn : Nat) :=
  eqR 8 i 0 +: spanR 9 i (xs a i) (Nat.min up (xe a i)) +:
    spanR 10 i (Nat.max dn (xs a i)) (xe a i)
def caps (a i up dn : Nat) :=
  eager i fun u => eager up fun v => eager dn fun w => caps0 a u v w
def flat (a i x : Nat) := spanR 14 i (Nat.max x (xs a i)) (2*a+18-i+1)

def nc0 (n a j lo hi i x : Nat) : C :=
  let c := 2*j-(n+1)
  let e := 2*a+18-i-x
  let m := i-x
  let q := n+2-3*a
  let A := Nat.max (3*a-i-2*x) (2-x)
  let s := i+x-2*a
  whenC (Nat.beq i j) (ge 1 0 0) +:
  whenC (Nat.beq (i+1) j) (flipC (ge 1 0 0) +: diffC c (x+2) (ge 0 0 0)) +:
  whenC (Nat.ble (lo+1) i)
    (flipC (m *: eqR 2 i x) +: flipC ((2*A) *: ge 3 i x) +: (m-2) *: ge 4 i x) +:
  whenC (Nat.ble (i+1) hi)
    (flipC ((n-i) *: eqR 5 i x) +: (2*e) *: ge 6 i x +: diffC e x (ge 7 i x)) +:
  flipC (caps a i x x) +:
  whenC (Nat.ble (i+2) hi) (diffC s (n-2*a) (flat a i x)) +:
  whenC (Nat.ble (lo+1) i && Nat.ble (i+1) hi) (diffC (3*s) (2*q) (flat a (i-1) x)) +:
  whenC (Nat.ble (lo+2) i) ((3*s) *: flat a (i-2) x)

def nc (n a j lo hi i x : Nat) : C :=
  eager i fun u => eager x fun v => nc0 n a j lo hi u v

def ic0 (i x d : Nat) : C :=
  let t := i-1
  let z := x+d
  eqR 2 i x +: whenC (Nat.ble 1 d) (ge 3 i x) +:
  flipC ((d-1) *: ge 4 i x) +: eqR 5 t z +:
  whenC (Nat.beq d 0) (flipC (ge 6 t z)) +: d *: ge 7 t z

def ic (i x d : Nat) : C :=
  eager i fun u => eager x fun v => eager d fun w => ic0 u v w
def bin : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | m+1, k+1 => bin m k + bin m (k+1)

def sumC (lo hi : Nat) (f : Nat → C) : C :=
  (sums (hi+1-lo) (fun k => (eager (lo+k) f).1),sums (hi+1-lo) (fun k => (eager (lo+k) f).2))

def yc0 (n a L lo hi h m w : Nat) : C :=
  sumC (Nat.max lo (h-m)) (Nat.min h hi) (fun i =>
    eager (h-i) fun k =>
    let dn := Nat.max w (L-m + (bif Nat.ble 1 k then 1 else 0))
    (eager m fun u => eager k fun v => bin u v) *: (caps a i (w+k) dn +: flipC ((L-m) *: ge 11 i k) +:
      whenC (Nat.ble 1 k) (k *: ge 11 i (k-1)))) +:
  whenC (Nat.ble (h+1) hi)
    (flipC ((n-h) *: eqR 12 h 0 +: diffC (n-h+m) L (ge 13 h m))) +:
  whenC (Nat.ble (lo+1) h && Nat.ble h hi)
    ((h-m-w) *: (eqR 12 (h-1) 0 +: ge 13 (h-1) m))

def yc (n a L lo hi h m w : Nat) : C :=
  eager h fun x => eager m fun y => eager w fun z => yc0 n a L lo hi x y z
def seqC (lo hi : Nat) (f : Nat → C) :=
  (List.range (hi+1-lo)).map (fun t => f (lo+t))
def joinC (lo hi : Nat) (f : Nat → List C) :=
  (List.range (hi+1-lo)).flatMap (fun t => f (lo+t))

def matrix (v : Key) (p : Nat) :=
  let n := v.n
  let a := v.a
  let j := v.j
  let lo := Nat.max a (j-p)
  let hi := Nat.min n (j+p-1)
  let L := 2*a+18-n
  joinC lo hi (fun i => seqC (lowX n a i) (xe a i) (nc n a j lo hi i)) ++
  joinC (lo+1) hi (fun i => joinC (lowX n a i) (xe a i) (fun x =>
    bif Nat.ble x (xe a (i-1)) then
      seqC (lowX n a (i-1)-x) (xe a (i-1)-x) (ic i x)
    else [])) ++
  joinC lo (Nat.min n (hi+L)) (fun h =>
    joinC (h-hi) (Nat.min L (h-a)) (fun m =>
      seqC (Nat.max (L-m) (2*a-h)) (Nat.min (h-m) (2*a+18-h-m)) (yc n a L lo hi h m)))

def verified (v : Key) (p size : Nat) (w : Vec) :=
  let cs := matrix v p
  window v && Nat.ble 1 p && Nat.ble p 3 && Nat.beq cs.length size &&
    Nat.ble 1 (w 0) && allL (validCol w) cs

def solved (v : Key) (p size : Nat) :=
  window v = true ∧ 1 ≤ p ∧ p ≤ 3 ∧ (matrix v p).length = size ∧ ¬ possible (matrix v p)

theorem certify {v p size} (w : Vec) (h : verified v p size w = true) : solved v p size := by
  have h1 := band_l h
  have h2 := band_l h1
  have h3 := band_l h2
  have h4 := band_l h3
  exact ⟨band_l h4, Nat.le_of_ble_eq_true (band_r h4), Nat.le_of_ble_eq_true (band_r h3),
      eq_of_nbeq (band_r h2), exclude (m := 262144) (w := w) (by decide)
        (Nat.le_of_ble_eq_true (band_r h1)) (band_r h)⟩
#print axioms certify
#print axioms matrix
end TreeGap

namespace TreeGap
inductive Table where
  | e
  | t (address weight : Nat) (lt gt : Table)
def look (r : Nat) : Table → Nat
  | .e => 0
  | .t a w l h => bif Nat.beq r a then w else bif Nat.ble r a then look r l else look r h
def dual (t : Table) (r : Nat) := eager r (fun i => look i t)
end TreeGap
