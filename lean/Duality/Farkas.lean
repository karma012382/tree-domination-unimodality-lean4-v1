import Duality.Base
set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedVariables false

namespace Duality

def nthN (l : List Nat) (j : Nat) : Nat := nth 0 l j

theorem nsum_eq_zero {f : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → f i = 0) → nsum f n = 0
  | 0, _ => rfl
  | n+1, h => by
    show nsum f n + f n = 0
    rw [nsum_eq_zero (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem nsum_swap (f : Nat → Nat → Nat) (m : Nat) :
    ∀ n, nsum (fun i => nsum (fun j => f i j) m) n = nsum (fun j => nsum (fun i => f i j) n) m
  | 0 => (nsum_eq_zero (fun _ _ => rfl)).symm
  | n+1 => by
    show nsum (fun i => nsum (fun j => f i j) m) n + nsum (fun j => f n j) m =
      nsum (fun j => nsum (fun i => f i j) n + f n j) m
    rw [nsum_swap f m n, nsum_add]

theorem nsum_mul_left (c : Nat) (f : Nat → Nat) : ∀ n, c * nsum f n = nsum (fun i => c * f i) n
  | 0 => Nat.mul_zero c
  | n+1 => by
    show c * (nsum f n + f n) = nsum (fun i => c * f i) n + c * f n
    rw [Nat.left_distrib, nsum_mul_left c f n]

theorem nsum_mul_right (c : Nat) (f : Nat → Nat) (n : Nat) : nsum f n * c = nsum (fun i => f i * c) n := by
  rw [Nat.mul_comm, nsum_mul_left]
  exact nsum_congr (fun i _ => Nat.mul_comm c (f i))

theorem nmul_assoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c+1 => by rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, nmul_assoc a b c]

theorem nsum_const (c : Nat) : ∀ n, nsum (fun _ => c) n = n * c
  | 0 => (Nat.zero_mul c).symm
  | n+1 => by
    show nsum (fun _ => c) n + c = (n+1) * c
    rw [nsum_const c n, Nat.succ_mul]

theorem ncancel_l : ∀ (a : Nat) {b c : Nat}, a + b ≤ a + c → b ≤ c
  | 0, b, c, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a+1, b, c, h => by
    rw [Nat.succ_add, Nat.succ_add] at h; exact ncancel_l a (Nat.le_of_succ_le_succ h)

theorem nsum_le_single {f : Nat → Nat} {k : Nat} : ∀ {n : Nat}, (∀ i, i < n → i ≠ k → f i = 0) → nsum f n ≤ f k
  | 0, _ => Nat.zero_le _
  | n+1, h => by
    show nsum f n + f n ≤ f k
    cases Nat.decEq n k with
    | isTrue e =>
      rw [nsum_eq_zero (fun i hi => h i (Nat.lt_succ_of_lt hi) (fun e' => by
          rw [e'] at hi; rw [e] at hi; exact Nat.lt_irrefl k hi)),
        Nat.zero_add, e]
      exact Nat.le_refl _
    | isFalse e =>
      rw [h n (Nat.lt_succ_self n) e, Nat.add_zero]
      exact nsum_le_single (fun i hi hne => h i (Nat.lt_succ_of_lt hi) hne)

theorem le_nsum_term {f : Nat → Nat} {k : Nat} : ∀ {n : Nat}, k < n → f k ≤ nsum f n
  | 0, hk => absurd hk (Nat.not_lt_zero k)
  | n+1, hk => by
    show f k ≤ nsum f n + f n
    cases lt_succ_cases hk with
    | inl h' => exact Nat.le_trans (le_nsum_term h') (Nat.le_add_right _ _)
    | inr h' => rw [h']; exact Nat.le_add_left _ _

def vaddN : List Nat → List Nat → List Nat
  | [], v => v
  | a :: u, [] => a :: u
  | a :: u, b :: v => (a + b) :: vaddN u v

def vscN (c : Nat) : List Nat → List Nat
  | [] => []
  | a :: u => (c * a) :: vscN c u

def linN : List Nat → List (List Nat) → List Nat
  | [], _ => []
  | _ :: _, [] => []
  | a :: as, r :: rs => vaddN (vscN a r) (linN as rs)

theorem nthN_nil (j : Nat) : nthN [] j = 0 := by cases j <;> rfl

theorem nth_vaddN : ∀ (u v : List Nat) (j : Nat), nthN (vaddN u v) j = nthN u j + nthN v j
  | [], v, j => by rw [nthN_nil, Nat.zero_add]; rfl
  | a :: u, [], j => by rw [nthN_nil, Nat.add_zero]; rfl
  | a :: u, b :: v, 0 => rfl
  | a :: u, b :: v, j+1 => nth_vaddN u v j

theorem nth_vscN (c : Nat) : ∀ (u : List Nat) (j : Nat), nthN (vscN c u) j = c * nthN u j
  | [], j => by show nthN [] j = c * nthN [] j; rw [nthN_nil, Nat.mul_zero]
  | a :: u, 0 => rfl
  | a :: u, j+1 => nth_vscN c u j

theorem nth_linN : ∀ (M : List (List Nat)) (y : List Nat) (j : Nat),
    nthN (linN y M) j = nsum (fun r => nthN y r * nthN (nth [] M r) j) M.length
  | [], [], j => nthN_nil j
  | [], _ :: _, j => nthN_nil j
  | r :: rs, [], j => by
    show nthN [] j = _
    rw [nthN_nil]
    exact (nsum_eq_zero (fun i _ => by show nthN [] i * _ = 0; rw [nthN_nil, Nat.zero_mul])).symm
  | r :: rs, a :: as, j => by
    show nthN (vaddN (vscN a r) (linN as rs)) j = nsum (fun i => nthN (a :: as) i * nthN (nth [] (r :: rs) i) j) (rs.length + 1)
    rw [nth_vaddN, nth_vscN, nth_linN rs as j, nsum_head]
    rfl

structure LP where
  ncol : Nat
  P : List (List Nat)
  N : List (List Nat)
  cp : List Nat
  cn : List Nat

def rowV (M : List (List Nat)) (r : Nat) (X : Nat → Nat) (ncol : Nat) : Nat :=
  nsum (fun j => nthN (nth [] M r) j * X j) ncol

def Feas (lp : LP) (L : Nat) (X : Nat → Nat) : Prop :=
  ∀ r, r < lp.P.length → rowV lp.P r X lp.ncol + nthN lp.cn r * L ≤ rowV lp.N r X lp.ncol + nthN lp.cp r * L

def LPFeasible (lp : LP) : Prop := ∃ L X, 1 ≤ L ∧ Feas lp L X

def dotN (y c : List Nat) (m : Nat) : Nat := nsum (fun r => nthN y r * nthN c r) m

def leL : List Nat → List Nat → Bool
  | [], _ => true
  | a :: u, [] => Nat.beq a 0 && leL u []
  | a :: u, b :: v => Nat.ble a b && leL u v

theorem leL_spec : ∀ (u v : List Nat), leL u v = true → ∀ j, nthN u j ≤ nthN v j
  | [], v, _, j => by rw [nthN_nil]; exact Nat.zero_le _
  | a :: u, [], h, 0 => by
    show a ≤ nthN [] 0
    rw [eq_of_nbeq (band_l h)]; exact Nat.zero_le _
  | a :: u, [], h, j+1 => leL_spec u [] (band_r h) j
  | a :: u, b :: v, h, 0 => Nat.le_of_ble_eq_true (band_l h)
  | a :: u, b :: v, h, j+1 => leL_spec u v (band_r h) j

def farkasOK (lp : LP) (y : List Nat) : Bool :=
  Nat.beq lp.N.length lp.P.length &&
  leL (linN y lp.N) (linN y lp.P) &&
  Nat.ble (dotN y lp.cp lp.P.length + 1) (dotN y lp.cn lp.P.length)

theorem wsum_rows (M : List (List Nat)) (y : List Nat) (X : Nat → Nat) (ncol : Nat) :
    nsum (fun r => nthN y r * rowV M r X ncol) M.length = nsum (fun j => nthN (linN y M) j * X j) ncol := by
  show nsum (fun r => nthN y r * nsum (fun j => nthN (nth [] M r) j * X j) ncol) M.length = _
  rw [nsum_congr (fun r _ => nsum_mul_left (nthN y r) _ ncol), nsum_swap]
  refine nsum_congr (fun j _ => ?_)
  rw [nth_linN, nsum_mul_right]
  exact nsum_congr (fun r _ => (nmul_assoc _ _ _).symm)

theorem farkas_sound (lp : LP) (y : List Nat) (h : farkasOK lp y = true) : ¬ LPFeasible lp := by
  intro ⟨L, X, hL, hF⟩
  have h1 := band_l h
  have hlen : lp.N.length = lp.P.length := eq_of_nbeq (band_l h1)
  have hcol := band_r h1
  have hrhs := Nat.le_of_ble_eq_true (band_r h)
  have hs : nsum (fun r => nthN y r * (rowV lp.P r X lp.ncol + nthN lp.cn r * L)) lp.P.length ≤
      nsum (fun r => nthN y r * (rowV lp.N r X lp.ncol + nthN lp.cp r * L)) lp.P.length :=
    nsum_le (fun r hr => Nat.mul_le_mul_left _ (hF r hr))
  have ex : ∀ (M : List (List Nat)) (c : List Nat), M.length = lp.P.length →
      nsum (fun r => nthN y r * (rowV M r X lp.ncol + nthN c r * L)) lp.P.length =
        nsum (fun j => nthN (linN y M) j * X j) lp.ncol + dotN y c lp.P.length * L := by
    intro M c hM
    rw [nsum_congr (fun r _ => Nat.left_distrib (nthN y r) _ _), nsum_add, ← hM, wsum_rows, hM]
    refine congrArg (fun z => nsum (fun j => nthN (linN y M) j * X j) lp.ncol + z) ?_
    show _ = nsum (fun r => nthN y r * nthN c r) lp.P.length * L
    rw [nsum_mul_right]
    exact nsum_congr (fun r _ => (nmul_assoc _ _ _).symm)
  rw [ex lp.P lp.cn rfl, ex lp.N lp.cp hlen] at hs
  have hc : nsum (fun j => nthN (linN y lp.N) j * X j) lp.ncol ≤ nsum (fun j => nthN (linN y lp.P) j * X j) lp.ncol :=
    nsum_le (fun j _ => Nat.mul_le_mul_right _ (leL_spec _ _ hcol j))
  have h2 := Nat.le_trans hs (Nat.add_le_add_right hc _)
  have h3 := Nat.le_of_mul_le_mul_right (ncancel_l _ h2) hL
  exact Nat.not_succ_le_self _ (Nat.le_trans hrhs h3)

def colEq (lp : LP) (y : List Nat) : Bool :=
  leL (linN y lp.N) (linN y lp.P) && leL (linN y lp.P) (linN y lp.N)

theorem colEq_spec {lp : LP} {y : List Nat} (h : colEq lp y = true) (j : Nat) :
    nthN (linN y lp.N) j = nthN (linN y lp.P) j :=
  Nat.le_antisymm (leL_spec _ _ (band_l h) j) (leL_spec _ _ (band_r h) j)

def feasB (lp : LP) (L : Nat) (X : List Nat) : Bool :=
  allN (fun r => Nat.ble (rowV lp.P r (nthN X) lp.ncol + nthN lp.cn r * L)
    (rowV lp.N r (nthN X) lp.ncol + nthN lp.cp r * L)) lp.P.length

theorem feasB_spec {lp : LP} {L : Nat} {X : List Nat} (h : feasB lp L X = true) : Feas lp L (nthN X) :=
  fun r hr => Nat.le_of_ble_eq_true (allN_spec h r hr)

def BinFeas (a B L : Nat) (X : Nat → Nat → Nat) : Prop :=
  (∀ b, b < B → nsum (fun i => X i b) a ≤ L) ∧ (∀ i, i < a → L ≤ nsum (fun b => X i b) B)

theorem bin_le {a B L : Nat} {X : Nat → Nat → Nat} (hL : 1 ≤ L) (h : BinFeas a B L X) : a ≤ B := by
  have e1 : a * L ≤ nsum (fun i => nsum (fun b => X i b) B) a := by
    rw [← nsum_const L a]; exact nsum_le h.2
  have e2 : nsum (fun b => nsum (fun i => X i b) a) B ≤ B * L := by
    rw [← nsum_const L B]; exact nsum_le h.1
  rw [nsum_swap] at e1
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans e1 e2) hL

theorem bin_feas {a B : Nat} (h : a ≤ B) : BinFeas a B 1 (fun i b => bif Nat.beq i b then 1 else 0) := by
  refine ⟨fun b _ => ?_, fun i hi => ?_⟩
  · refine Nat.le_trans (nsum_le_single (k := b) (fun i _ hne => ?_)) ?_
    · show (bif Nat.beq i b then 1 else 0) = 0
      rw [nbeq_false hne]; rfl
    · show (bif Nat.beq b b then 1 else 0) ≤ 1
      rw [nbeq_self]; exact Nat.le_refl 1
  · have := le_nsum_term (f := fun b => bif Nat.beq i b then 1 else 0) (Nat.lt_of_lt_of_le hi h)
    rw [show (bif Nat.beq i i then (1:Nat) else 0) = 1 by rw [nbeq_self]; rfl] at this
    exact this

theorem bin_iff (a B : Nat) : (∃ L X, 1 ≤ L ∧ BinFeas a B L X) ↔ a ≤ B :=
  ⟨fun ⟨_, _, hL, hX⟩ => bin_le hL hX, fun h => ⟨1, _, Nat.le_refl 1, bin_feas h⟩⟩

end Duality
