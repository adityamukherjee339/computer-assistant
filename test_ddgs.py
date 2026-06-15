from duckduckgo_search import DDGS

results = DDGS().text("instagram", max_results=1)
if results:
    print(results[0]['href'])
else:
    print("No results")
