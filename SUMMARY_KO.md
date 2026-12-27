# Domination polynomials of trees: gap nine and a new order bound

Every tree of domination gap nine has a unimodal domination polynomial; this is the first gap left open by Schaller [3]. For every gap g, a tree of order n with a nonunimodal domination polynomial satisfies n ≤ min(g² − g/2, 63g²/64). The bound is an explicit combination of Schaller's structural inequalities and holds for all gaps at once. For gap nine, Lean checks integer certificates for all 460 parameter triples at orders 40 through 77, and the enumerations of Schaller [3] and Imanov [4] cover the smaller orders.

Kangsu Kim (KΛRMA Research)  
ORCID 0009-0003-3133-8151  
KARMA082@proton.me

## 트리 지배 다항식의 단봉성과 간극 9

지배 간극이 9인 모든 트리의 지배 다항식은 단봉이다. Schaller [3]가 남긴 첫 간극이다. 간극은 포함 관계로 극소인 지배집합의 최대 크기와 최소 크기의 차다.

**정리 1**은 단봉성이 깨지는 트리의 꼭짓점 수에 대해 모든 간극에서 n ≤ min(g² − g/2, 63g²/64)를 증명한다. Schaller의 구조 부등식을 결합한 수기 증명이다. 내림한 상한은 간극 9와 12 이상에서 더 작고, 11에서는 양쪽 모두 115다. 간극 10에서는 Schaller의 94가 더 작다.

**정리 2**는 간극 9에 관한 결론이다. Schaller의 환원과 28 이하 열거, Imanov [4]의 29~39 열거를 쓴다. Imanov는 39 이하 트리 205,683,441,527,953개를 열거했고 모두 단봉이라고 보고했다. 40~77의 정수계 460개는 Lean에서 배제했고 422,056열을 정수로 검산했다. 정리 1은 76까지로 줄이지만 정리 2는 77도 포함해 정리 1에 의존하지 않는다.

모든 그래프에 관한 추측 [1]에는 이분 그래프를 포함한 반례 [5,6]가 보고됐다. 트리에서는 Beaton과 Schoonhoven [2]이 간극 2 이하, Hong [7]이 숲에서 4 이하, Schaller [3]가 트리에서 8 이하를 다뤘다. 충분히 큰 트리에 관한 Heilman의 미심사 보고서 [8]는 이 증명에 쓰지 않는다. 간극 10 이상의 남은 유한 구간은 여기서 해결하지 않았다. 참고문헌 번호는 원고와 같다.

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.
