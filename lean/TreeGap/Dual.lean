import Duality.Farkas
set_option genInjectivity false
set_option genCtorIdx false
namespace TreeGap
open Duality
abbrev Vec := Nat → Nat
abbrev Mat := Nat → Vec

def dot (n : Nat) (u v : Vec) := nsum (fun j => u j * v j) n
def col (m : Nat) (A : Mat) (w : Vec) (j : Nat) := nsum (fun i => w i * A i j) m

theorem transpose (m n : Nat) (A : Mat) (w x : Vec) :
    dot m w (fun i => dot n (A i) x) = dot n (col m A w) x := by
  unfold dot col
  rw [nsum_congr (fun i _ => nsum_mul_left (w i) _ n), nsum_swap]
  refine nsum_congr (fun j _ => ?_)
  rw [nsum_mul_right]
  exact nsum_congr (fun i _ => (nmul_assoc _ _ _).symm)

def feasible (m n : Nat) (P N : Mat) (b d : Vec) :=
  ∃ x : Vec, ∀ i, i < m → dot n (N i) x + b i ≤ dot n (P i) x + d i

theorem farkas {m n : Nat} {P N : Mat} {b d : Vec} (w : Vec)
    (hc : ∀ j, j < n → col m P w j ≤ col m N w j)
    (hb : dot m w d < dot m w b) : ¬ feasible m n P N b d := by
  intro ⟨x,h⟩
  have hs := nsum_le (fun i hi => Nat.mul_le_mul_left (w i) (h i hi))
  rw [nsum_congr (fun i _ => Nat.left_distrib (w i) _ _), nsum_add,
      nsum_congr (g := fun i => w i * dot n (P i) x + w i * d i)
        (fun i _ => Nat.left_distrib (w i) _ _), nsum_add] at hs
  change dot m w (fun i => dot n (N i) x) + dot m w b ≤
         dot m w (fun i => dot n (P i) x) + dot m w d at hs
  rw [transpose, transpose] at hs
  have hj : dot n (col m P w) x ≤ dot n (col m N w) x :=
    nsum_le (fun j hj => Nat.mul_le_mul_right _ (hc j hj))
  exact Nat.not_le_of_gt hb (ncancel_l _ (Nat.le_trans hs (Nat.add_le_add_right hj _)))

def last (m : Nat) {α : Type} (A : Nat → α) (c : α) (i : Nat) :=
  bif Nat.beq i m then c else A i

theorem farkasEq {m n : Nat} {P N : Mat} {b₁ b₂ c₁ c₂ : Vec} {d₁ rightOffset : Nat} (w : Vec)
    (hc : ∀ j, j < n → col (m+1) (last m P c₂) w j ≤ col (m+1) (last m N c₁) w j)
    (hb : dot (m+1) w (last m b₂ d₁) < dot (m+1) w (last m b₁ rightOffset)) :
    ¬ ∃ x : Vec, (∀ i, i < m → dot n (P i) x + b₂ i = dot n (N i) x + b₁ i) ∧
      dot n c₁ x + rightOffset ≤ dot n c₂ x + d₁ := by
  intro ⟨x,h,g⟩
  refine farkas w hc hb ⟨x, fun i hi => ?_⟩
  unfold last
  cases lt_succ_cases hi with
  | inl lt =>
    rw [nbeq_false (ne_of_lt' lt)]
    exact Nat.le_of_eq (h i lt).symm
  | inr eq =>
    rw [eq,nbeq_self]
    exact g

def basis (i r : Nat) := bif Nat.beq i r then 1 else 0
theorem evalBasis {i m : Nat} (w : Vec) (hi : i < m) :
    nsum (fun r => w r * basis i r) m = w i := by
  have e : w i * basis i i = w i := by unfold basis; rw [nbeq_self]; exact Nat.mul_one _
  apply Nat.le_antisymm
  · refine Nat.le_trans (nsum_le_single (k := i) (fun r _ ne => ?_)) (Nat.le_of_eq e)
    unfold basis
    rw [nbeq_false (fun h => ne h.symm)]
    exact Nat.mul_zero _
  · exact Nat.le_trans (Nat.le_of_eq e.symm) (le_nsum_term (f := fun r => w r * basis i r) hi)

structure Form (m : Nat) where
  run : Vec → Nat
  spec : ∀ w : Vec, nsum (fun r => w r * run (basis r)) m = run w

variable {m : Nat}
def zeroF : Form m :=
  ⟨fun _ => 0, fun _ => nsum_eq_zero (fun _ _ => Nat.mul_zero _)⟩

def atom (i : Nat) : Form m :=
  if h : i < m then
    ⟨fun w => w i, fun w => by
      have a := evalBasis w h
      refine Eq.trans (nsum_congr (fun r _ => ?_)) a
      show w r * basis r i = _
      unfold basis
      cases Nat.decEq r i with
      | isTrue e => rw [e]
      | isFalse e => rw [nbeq_false e,nbeq_false (fun h => e h.symm)]⟩
  else zeroF

def plus (a b : Form m) : Form m :=
  ⟨fun w => a.run w + b.run w, fun w => by
    rw [nsum_congr (fun r _ => Nat.left_distrib (w r) _ _), nsum_add,a.spec,b.spec]⟩

def times (k : Nat) (a : Form m) : Form m :=
  ⟨fun w => a.run w * k, fun w => by
    rw [nsum_congr (fun r _ => (nmul_assoc (w r) _ k).symm), ← nsum_mul_right,a.spec]⟩

abbrev Column (k : Nat) := Form k × Form k
def atRow (cs : List (Column m)) (s : Column m → Form m) (r j : Nat) :=
  (s (nth (zeroF,zeroF) cs j)).run (basis r)
def validCol (w : Vec) (c : Column m) := Nat.ble (c.1.run w) (c.2.run w)
theorem nthValid {w : Vec} : ∀ {cs : List (Column m)}, allL (validCol w) cs = true →
    ∀ j, j < cs.length → validCol w (nth (zeroF,zeroF) cs j) = true
  | [], _, j, hj => absurd hj (Nat.not_lt_zero j)
  | _ :: _, h, 0, _ => band_l h
  | _ :: _, h, j+1, hj => nthValid (band_r h) j (Nat.le_of_succ_le_succ hj)

def possible (cs : List (Column m)) :=
  feasible m cs.length (atRow cs Prod.fst) (atRow cs Prod.snd) (basis 0) (fun _ => 0)

theorem exclude {cs : List (Column m)} {w : Vec} (hm : 0 < m)
    (hw : 0 < w 0) (h : allL (validCol w) cs = true) : ¬ possible cs := by
  refine farkas w (fun j hj => ?_) ?_
  · let c := nth (zeroF,zeroF) cs j
    exact Nat.le_trans (Nat.le_of_eq (c.1.spec w)) (Nat.le_trans
      (Nat.le_of_ble_eq_true (nthValid h j hj)) (Nat.le_of_eq (c.2.spec w).symm))
  · unfold dot
    rw [nsum_eq_zero (fun _ _ => Nat.mul_zero _), evalBasis w hm]
    exact hw
#print axioms farkasEq
#print axioms exclude
end TreeGap
