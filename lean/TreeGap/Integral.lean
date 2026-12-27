import TreeGap.Dual
set_option genInjectivity false
set_option genCtorIdx false
namespace TreeGap
open NatRing Duality
abbrev ZVec := Nat → Int
abbrev ZMat := Nat → ZVec

def pos : Int → Nat
  | .ofNat n => n
  | .negSucc _ => 0
def neg : Int → Nat
  | .ofNat _ => 0
  | .negSucc n => n+1
theorem parts (z : Int) : z = sn (pos z) (neg z) := by
  cases z with
  | ofNat n => exact (sn_zero n).symm
  | negSucc n => rfl

theorem snNonneg {u v : Nat} (h : (sn u v).NonNeg) : v ≤ u := by
  cases nat_split u v with
  | inl q =>
    obtain ⟨k,e⟩ := q
    rw [e]
    exact Nat.le_add_right _ _
  | inr q =>
    obtain ⟨k,e⟩ := q
    rw [e,sn_negv] at h
    cases h

theorem leParts {a b c d : Nat} (h : sn a b ≤ sn c d) : a+d ≤ c+b := by
  change (sn c d + -(sn a b)).NonNeg at h
  rw [neg_sn,sn_add,Nat.add_comm d a] at h
  exact snNonneg h

theorem posOf {z : Int} (h : 0 ≤ z) : z = Int.ofNat (pos z) := by
  change (z + -0).NonNeg at h
  rw [Int.neg_zero, Int.add_zero] at h
  cases h
  rfl

theorem productParts (x a b : Nat) :
    Int.ofNat x * sn a b = sn (x*a) (x*b) := by
  induction x with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_mul,zmul_comm]
    cases sn a b <;> rfl
  | succ x ih =>
    rw [zsucc_mul,ih,sn_add,Nat.succ_mul,Nat.succ_mul]

def zsum (f : ZVec) : Nat → Int
  | 0 => 0
  | n+1 => zsum f n + f n
def zdot (n : Nat) (a x : ZVec) := zsum (fun j => a j * x j) n
def pp (a : ZVec) (i : Nat) := pos (a i)
def nn (a : ZVec) (i : Nat) := neg (a i)

theorem sumParts {f : ZVec} {P N : Vec} : ∀ {n : Nat},
    (∀ j, j < n → f j = sn (P j) (N j)) →
    zsum f n = sn (nsum P n) (nsum N n)
  | 0, _ => rfl
  | n+1, h => by
    show zsum f n + f n = sn (nsum P n + P n) (nsum N n + N n)
    rw [sumParts (fun j hj => h j (Nat.lt_succ_of_lt hj)),h n (Nat.lt_succ_self n),sn_add]

theorem dotParts {n : Nat} (a x : ZVec) (h : ∀ j, j < n → 0 ≤ x j) :
    zdot n a x = sn (dot n (pp a) (pp x)) (dot n (nn a) (pp x)) := by
  refine sumParts (fun j hj => ?_)
  show a j * x j = sn (pos (a j) * pos (x j)) (neg (a j) * pos (x j))
  calc
    _ = Int.ofNat (pos (x j)) * sn (pos (a j)) (neg (a j)) :=
      (zmul_comm _ _).trans (congr (congrArg (fun u v : Int => u*v) (posOf (h j hj))) (parts (a j)))
    _ = _ := by rw [productParts,Nat.mul_comm (pos (x j)),Nat.mul_comm (pos (x j))]

def weighted (m : Nat) (w : Vec) (a : ZVec) :=
  zsum (fun i => Int.ofNat (w i) * a i) m

theorem weightParts (m : Nat) (w : Vec) (a : ZVec) :
    weighted m w a = sn (dot m w (pp a)) (dot m w (nn a)) := by
  refine sumParts (fun i _ => ?_)
  exact (congrArg (fun z => Int.ofNat (w i) * z) (parts (a i))).trans
    (productParts (w i) _ _)

theorem intInfeasible {m n : Nat} (A : ZMat) (b : ZVec) (w : Vec)
    (hc : ∀ j, j < n → weighted m w (fun i => A i j) ≤ 0)
    (hb : 0 < weighted m w b) :
    ¬ ∃ x : ZVec, (∀ j, j < n → 0 ≤ x j) ∧ ∀ i, i < m → b i ≤ zdot n (A i) x := by
  intro ⟨x,hx,h⟩
  refine farkas (m := m) (n := n) (P := fun i => pp (A i)) (N := fun i => nn (A i))
    (b := pp b) (d := nn b) w (fun j hj => ?_) ?_ ⟨pp x,fun i hi => ?_⟩
  · have a := hc j hj
    rw [weightParts] at a
    have k := leParts (c := 0) (d := 0) a
    rw [Nat.zero_add] at k
    exact k
  · rw [weightParts] at hb
    have k := leParts (a := 1) (b := 0) hb
    rw [Nat.add_comm 1] at k
    exact k
  · have a := h i hi
    rw [dotParts _ _ hx,parts (b i)] at a
    have k := leParts a
    rw [Nat.add_comm (pos (b i))] at k
    exact k

def augmented (m : Nat) (A : ZMat) (c : ZVec) := last m A (fun j => -c j)
def constants (m : Nat) (b : ZVec) (d : Int) := last m b (-d)

theorem negDot (c x : ZVec) : ∀ n, zdot n (fun j => -c j) x = -(zdot n c x)
  | 0 => rfl
  | n+1 => by
    show zdot n (fun j => -c j) x + -c n * x n = -(zdot n c x + c n * x n)
    rw [negDot c x n,zneg_mul,zneg_add_distrib]

theorem integerFarkas {m n : Nat} (A : ZMat) (b c : ZVec) (d : Int) (w : Vec)
    (hc : ∀ j, j < n → weighted (m+1) w (fun i => augmented m A c i j) ≤ 0)
    (hb : 0 < weighted (m+1) w (constants m b d)) :
    ¬ ∃ x : ZVec, (∀ j, j < n → 0 ≤ x j) ∧
      (∀ i, i < m → zdot n (A i) x = b i) ∧ zdot n c x ≤ d := by
  intro ⟨x,hx,he,hf⟩
  refine intInfeasible (augmented m A c) (constants m b d) w hc hb ⟨x,hx,fun i hi => ?_⟩
  unfold constants augmented last
  cases lt_succ_cases hi with
  | inl h =>
    rw [nbeq_false (ne_of_lt' h)]
    change b i ≤ zdot n (A i) x
    rw [he i h]
    change (b i + -b i).NonNeg
    rw [zadd_comm,zneg_add]
    exact Int.NonNeg.mk 0
  | inr e =>
    rw [e,nbeq_self]
    change -d ≤ zdot n (fun j => -c j) x
    rw [negDot]
    change (-(zdot n c x) + -(-d)).NonNeg
    rw [Int.neg_neg,zadd_comm]
    exact hf
#print axioms integerFarkas
end TreeGap
